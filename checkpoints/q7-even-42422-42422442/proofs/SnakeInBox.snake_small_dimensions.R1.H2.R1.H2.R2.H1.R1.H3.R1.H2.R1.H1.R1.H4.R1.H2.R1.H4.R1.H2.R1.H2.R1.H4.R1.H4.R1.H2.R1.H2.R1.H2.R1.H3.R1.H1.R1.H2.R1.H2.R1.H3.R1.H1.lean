import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s34062 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3187075) (lf 129753378816036) (lf 57349)) (node (lf 1269787) (lf 864791188510081078) (lf 1269787) (lf 1269787)) (node (lf 1548467) (lf 117658348077086) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 140754333909014) (lf 1728715) (lf 1728715))) (node (node (lf 13355901063) (lf 3391797) (lf 7305703376888051138596) (lf 13355901063)) (node (lf 3288653861) (lf 6420178585559972954128) (lf 3288653861) (lf 3288653861)) (node (lf 1663171) (lf 8855401021365870575662) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1130511270421233712) (lf 1892515) (lf 1892515))) (node (node (lf 10671497359) (lf 3162467) (lf 10671497359) (lf 10671497359)) (node (lf 91277957943850287122169894) (lf 783709903146827800) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344237589254090412032012) (lf 1080981565829988428) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 59930564993069) (lf 140754334449752) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 117110136283283) (lf 89620398833688) (lf 117110136283283) (lf 117110136283283)) (node (lf 7717969971) (lf 7896026204447548293148) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587159) (lf 1130531059214909452) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445818464107209818288) (lf 1153051256375050252) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1204363) (lf 3211529) (lf 108863462883376) (lf 1204363)) (node (lf 990895282651873428) (lf 116553870311491) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362575925) (lf 8264952087519248678956) (lf 4362575925) (lf 4362575925)) (node (lf 123160135106716) (lf 14496235547) (lf 123160135106716) (lf 123160135106716))) (node (node (lf 2885804043) (lf 3547567) (lf 9002803832771928522790) (lf 2885804043)) (node (lf 3020251147) (lf 94567664025616) (lf 3020251147) (lf 3020251147)) (node (lf 12027736550504384708614) (lf 963869282075770932) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 891820488761327684) (lf 7852564517) (lf 7852564517))) (node (node (lf 44533509398543) (lf 3244399) (lf 44533509398543) (lf 44533509398543)) (node (lf 131403384938639) (lf 1080947480969445400) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1130484879457419272) (lf 1712209) (lf 1712209)) (node (lf 1957999) (lf 78074452492296) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 89620667269148) (lf 1237015) (lf 1237015)) (node (lf 12685058213) (lf 8855401011470265925660) (lf 12685058213) (lf 12685058213)) (node (lf 9076798002144061472918) (lf 1130511268139532302) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 13724904574675183108148) (lf 7231862345302922264590) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630814725) (lf 3277079) (lf 118760544075846) (lf 4630814725)) (node (lf 352291) (lf 14362001443) (lf 352291) (lf 352291)) (node (lf 532543) (lf 963864884029259820) (lf 532543) (lf 532543)) (node (lf 53332555800657) (lf 792723704772952100) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 42334217707533) (lf 3457357) (lf 1153051258790969392) (lf 42334217707533)) (node (lf 90673421238059478307651620) (lf 7822284257551779889168) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14564253833) (lf 105565330604086) (lf 14564253833) (lf 14564253833)) (node (lf 7047274535) (lf 140750642962500) (lf 7047274535) (lf 7047274535))) (node (node (lf 114908697043081) (lf 3342711) (lf 114908697043081) (lf 114908697043081)) (node (lf 35737416622097) (lf 711654508132024348) (lf 35737416622097) (lf 35737416622097)) (node (lf 16174948497) (lf 1130522262853320712) (lf 16174948497) (lf 16174948497)) (node (lf 62129856946225) (lf 8560027915313891016712) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 118207768879239) (lf 963859941058854942) (lf 118207768879239) (lf 118207768879239)) (node (lf 12282388631) (lf 7822203200455068467230) (lf 12282388631) (lf 12282388631)) (node (lf 15101272279) (lf 882790749048438804) (lf 15101272279) (lf 15101272279)) (node (lf 16577880279) (lf 114359142055956) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 4764803079) (lf 3522847) (lf 129757942218856) (lf 4764803079)) (node (lf 1026919682161262724) (lf 684626313297985552) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1441187619047702576) (lf 8264961095818015064110) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564909264) (lf 936839992360697894) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 774704907479523466) (lf 3277145) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 130303739076749) (lf 6420169582758764707864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874766004360) (lf 1008911876090331200) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 9076870068535266164902) (lf 1062963871671484496) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1220629) (lf 774708755769425936) (lf 1220629) (lf 1220629)) (node (lf 106114751783057) (lf 7084333436405832597532) (lf 106114751783057) (lf 106114751783057)) (node (lf 64327135043605) (lf 698140415009931276) (lf 64327135043605) (lf 64327135043605)) (node (lf 141303419363537) (lf 91268860657676) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 13745439023113) (lf 11544059948) (lf 13745439023113) (lf 13745439023113)) (node (lf 1581239) (lf 100066161770526) (lf 1581239) (lf 1581239)) (node (lf 761939) (lf 1130494776001740822) (lf 761939) (lf 761939)) (node (lf 2105577) (lf 134150485868566) (lf 2105577) (lf 2105577))))) (node (node (node (node (lf 548871) (lf 3260675) (lf 17181212708) (lf 548871)) (node (lf 1302683) (lf 13087719478) (lf 1302683) (lf 1302683)) (node (lf 1564851) (lf 6715398563727063498796) (lf 1564851) (lf 1564851)) (node (lf 1663131) (lf 11141341222) (lf 1663131) (lf 1663131))) (node (node (lf 1677860873) (lf 3424567) (lf 8781532974780047196196) (lf 1677860873)) (node (lf 7046832167) (lf 711647911062257680) (lf 7046832167) (lf 7046832167)) (node (lf 11953868503918561476612) (lf 131953073193006) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1990851) (lf 1130517867491098672) (lf 1990851) (lf 1990851))) (node (node (lf 11745222795) (lf 3178857) (lf 11745222795) (lf 11745222795)) (node (lf 97318524510375) (lf 7822230218754297856024) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027382927) (lf 8855401042256591503444) (lf 14027382927) (lf 14027382927)) (node (lf 13429734148749317144620) (lf 1130534363923857512) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 117108257235077) (lf 963877532842246168) (lf 117108257235077) (lf 117108257235077)) (node (lf 16308936883) (lf 7896071240443822080028) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 1098963530625744908) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986896979) (lf 90169483231246) (lf 7986896979) (lf 7986896979)))) (node (node (node (lf 1597587) (lf 3244301) (lf 129754184122416) (lf 1597587)) (node (lf 34636696838159) (lf 131954482479180) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094074909) (lf 819749695282135084) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 16846225512) (lf 6510338079) (lf 6510338079))) (node (node (lf 13624254603) (lf 3260741) (lf 8560262118987189125158) (lf 13624254603)) (node (lf 11611234443) (lf 7822203192758487072784) (lf 11611234443) (lf 11611234443)) (node (lf 1630343) (lf 7896161325630509187124) (lf 1630343) (lf 1630343)) (node (lf 15638241445) (lf 972885282054144068) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 3375473) (lf 44533509398537) (lf 44533509398537)) (node (lf 8781442908838841073806) (lf 8855392002071987912728) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192721) (lf 738675560167014408) (lf 62128917192721) (lf 62128917192721)) (node (lf 13503521126143666995246) (lf 90169080578056) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 10940022812) (lf 47832447000599) (lf 47832447000599)) (node (lf 16443154581) (lf 131951865233436) (lf 16443154581) (lf 16443154581)) (node (lf 48934106603545) (lf 1130533258372415502) (lf 48934106603545) (lf 48934106603545)) (node (lf 16443547861) (lf 8707601871202370748430) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221568645) (lf 3522841) (lf 118761215164496) (lf 13221568645)) (node (lf 1400995) (lf 15033720928) (lf 1400995) (lf 1400995)) (node (lf 4228243487) (lf 7896161321232462676012) (lf 4228243487) (lf 4228243487)) (node (lf 1585320401457348688) (lf 972867689868099620) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42334217805837) (lf 3244369) (lf 1153040265150922822) (lf 42334217805837)) (node (lf 97318390292645) (lf 954842291477512208) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638143173) (lf 1080963973643862070) (lf 15638143173) (lf 15638143173)) (node (lf 7986798631) (lf 1044943975603830854) (lf 7986798631) (lf 7986798631))) (node (node (lf 936828446616682632) (lf 3416479) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 3288702993) (lf 8855148809891132719132) (lf 3288702993) (lf 3288702993)) (node (lf 102158438002440724053245970) (lf 1130533257969762312) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 62129722695761) (lf 7969741112153366380552) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145171) (lf 10603749406) (lf 118209782145171) (lf 118209782145171)) (node (lf 16577388711) (lf 6715425577628246376478) (lf 16577388711) (lf 16577388711)) (node (lf 14564384921) (lf 972862741596012564) (lf 14564384921) (lf 14564384921)) (node (lf 17249001717) (lf 135249863294996) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 2617434119) (lf 3326245) (lf 130857722298476) (lf 2617434119)) (node (lf 3154436103) (lf 83572547584016) (lf 3154436103) (lf 3154436103)) (node (lf 175926223011888) (lf 7822284274044454305838) (lf 175926223011888) (lf 175926223011888)) (node (lf 942181) (lf 1044926383417786406) (lf 942181) (lf 942181))) (node (node (lf 17043571204107) (lf 3391835) (lf 17043571204107) (lf 17043571204107)) (node (lf 8707655931444491223180) (lf 6420178589958019465240) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12175328511995280900106) (lf 8265096213702441074752) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1908967) (lf 1130537660848177232) (lf 1908967) (lf 1908967))) (node (node (lf 29139004497941) (lf 954870333050617872) (lf 29139004497941) (lf 29139004497941)) (node (lf 132504104607917) (lf 8855220867485170778140) (lf 132504104607917) (lf 132504104607917)) (node (lf 117112149942421) (lf 747682759690207244) (lf 117112149942421) (lf 117112149942421)) (node (lf 132507057856721) (lf 114358605185036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1261021641035644936) (lf 878307492130979886) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1581209) (lf 8855301933377975222302) (lf 1581209) (lf 1581209)) (node (lf 778267) (lf 1130511268676403222) (lf 778267) (lf 778267)) (node (lf 2056435) (lf 1153011674626949142) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1138821) (lf 3326211) (lf 118758396592166) (lf 1138821)) (node (lf 10478164980977407000588) (lf 963875884313002048) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1466539) (lf 7895990184446622285868) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 13153894427) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268778631) (lf 3506491) (lf 8707908128071660404772) (lf 10268778631)) (node (lf 7046733833) (lf 6420241635954756255760) (lf 7046733833) (lf 7046733833)) (node (lf 15369674949) (lf 8855256909476329340980) (lf 15369674949) (lf 15369674949)) (node (lf 7315726437) (lf 1130531061630828592) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745353871) (lf 3309929) (lf 11745353871) (lf 11745353871)) (node (lf 97318524477583) (lf 8264961083723387158552) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966907023) (lf 123159664394326) (lf 14966907023) (lf 14966907023)) (node (lf 132507057873069) (lf 1071986464089030764) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 117110136348821) (lf 10201096216) (lf 117110136348821) (lf 117110136348821)) (node (lf 8929043885775664726162) (lf 963856087936237596) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038389123694614) (lf 140754333827084) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577880243) (lf 114358739402766) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 1409359877) (lf 3375377) (lf 108864805060676) (lf 1409359877)) (node (lf 86441664369572064459407374) (lf 963886874261880867) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559197) (lf 100067101294636) (lf 12953559197) (lf 12953559197)) (node (lf 15101321431) (lf 16846274670) (lf 15101321431) (lf 15101321431))) (node (node (lf 1155085) (lf 3211591) (lf 8560226095687728234544) (lf 1155085)) (node (lf 8633859947400709554314) (lf 810727102864588816) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14430036103) (lf 8855401024664405458996) (lf 14430036103) (lf 14430036103)) (node (lf 16443547845) (lf 1062957274601717828) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605734408) (lf 3195253) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1450033) (lf 117657945423896) (lf 1450033) (lf 1450033)) (node (lf 1843409) (lf 1130500272620437512) (lf 1843409) (lf 1843409)) (node (lf 132507192058031) (lf 118756383326216) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 47832447049751) (lf 783715955963707422) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424633258023) (lf 774706002426953758) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937112) (lf 140754333843470) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1103514964915290292) (lf 1153012773601722382) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 11074183301) (lf 3473693) (lf 134154378182736) (lf 11074183301)) (node (lf 6778429477) (lf 16107462768) (lf 6778429477) (lf 6778429477)) (node (lf 12953575599) (lf 117659287601196) (lf 12953575599) (lf 12953575599)) (node (lf 141302345490649) (lf 1107975678689460260) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 95118293049483) (lf 3424597) (lf 8781695128555888640080) (lf 95118293049483)) (node (lf 130303739125901) (lf 9664299024) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564335753) (lf 8265105215404137693238) (lf 14564335753) (lf 14564335753)) (node (lf 15638257863) (lf 1130534361642156102) (lf 15638257863) (lf 15638257863))) (node (node (lf 936845489248239752) (lf 3441023) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 62125695672337) (lf 6715389547731715719196) (lf 62125695672337) (lf 62125695672337)) (node (lf 16309215443) (lf 1130537656016338952) (lf 16309215443) (lf 16309215443)) (node (lf 13577312605488510795824) (lf 1153018270757289992) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 118209782145159) (lf 810742501865848876) (lf 118209782145159) (lf 118209782145159)) (node (lf 105015642742935) (lf 8264952079822667284510) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777877) (lf 1130533258775068692) (lf 1777877) (lf 1777877)) (node (lf 16577798361) (lf 1153051256911921172) (lf 16577798361) (lf 16577798361)))) (node (node (node (lf 9597689991) (lf 3457321) (lf 17181818990) (lf 9597689991)) (node (lf 100617059360903) (lf 6715317483540607893520) (lf 100617059360903) (lf 100617059360903)) (node (lf 17248559281) (lf 105564793733166) (lf 17248559281) (lf 17248559281)) (node (lf 106994141370981130044981282) (lf 1071947981182058534) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 9961376916589078724614) (lf 3318163) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1433647) (lf 8855148807692109463576) (lf 1433647) (lf 1433647)) (node (lf 59928820162635) (lf 8855401031261475225664) (lf 59928820162635) (lf 59928820162635)) (node (lf 7449976939) (lf 1044953871208480856) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 9664225296) (lf 46732801187861) (lf 46732801187861)) (node (lf 1080969475564880044) (lf 7822230220953321111580) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002018649834406084) (lf 882790748511567884) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057660081) (lf 135249326424076) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 84122774184073) (lf 13087653934) (lf 84122774184073) (lf 84122774184073)) (node (lf 499755) (lf 1008893184392658974) (lf 499755) (lf 499755)) (node (lf 1810643) (lf 1130522263792844822) (lf 1810643) (lf 1810643)) (node (lf 210014103650366) (lf 1153051257046138902) (lf 210014103650366) (lf 210014103650366))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 134151559610406) (lf 1138823)) (node (lf 103914386137229) (lf 12885450816) (lf 103914386137229) (lf 103914386137229)) (node (lf 2056363) (lf 6715425585324827770924) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 13288824902) (lf 6241755165) (lf 6241755165))) (node (node (lf 10268844169) (lf 3440961) (lf 1153055656032239652) (lf 10268844169)) (node (lf 1333122667527847944) (lf 774698305845559312) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1630279) (lf 8265006135112823734324) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1130537658700693552) (lf 7852630117) (lf 7852630117))) (node (node (lf 26939175854093) (lf 3309933) (lf 26939175854093) (lf 26939175854093)) (node (lf 131403519221903) (lf 7896071238244798824472) (lf 131403519221903) (lf 131403519221903)) (node (lf 1071971074081079438) (lf 1130480481410842632) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 1080994218402152620) (lf 1108016360619688046) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822230220957885309074) (lf 783715955829489692) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 11363464594523139899412) (lf 7896161312436369653788) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 9076798002144061571270) (lf 747682759824424974) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1675403390463279188) (lf 130851414065166) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 2483134469) (lf 3522833) (lf 129755526299716) (lf 2483134469)) (node (lf 999903581552459918) (lf 14227767363) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564735) (lf 8265006130714777223212) (lf 1564735) (lf 1564735)) (node (lf 14967038111) (lf 16846340214) (lf 14967038111) (lf 14967038111))) (node (node (lf 42333143932939) (lf 3342663) (lf 1153040263674527792) (lf 42333143932939)) (node (lf 59926672416805) (lf 7822239221555506102288) (lf 59926672416805) (lf 59926672416805)) (node (lf 13356277897) (lf 864791189114060854) (lf 13356277897) (lf 13356277897)) (node (lf 1892455) (lf 1098986071620747332) (lf 1892455) (lf 1892455))) (node (node (lf 97316511015049) (lf 3162487) (lf 97316511015049) (lf 97316511015049)) (node (lf 62125695688749) (lf 6346391615862070296604) (lf 62125695688749) (lf 62125695688749)) (node (lf 15101206673) (lf 1130512367248523272) (lf 15101206673) (lf 15101206673)) (node (lf 1080995317913796782) (lf 17180983304) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 118207768879251) (lf 878307491057238046) (lf 118207768879251) (lf 118207768879251)) (node (lf 11437512784544503578662) (lf 8855211861385427648542) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384981) (lf 738675560972320788) (lf 14564384981) (lf 14564384981)) (node (lf 7986798679) (lf 90169885884436) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1105927) (lf 3408159) (lf 129756868477016) (lf 1105927)) (node (lf 125905692565637) (lf 5829855753602429288464) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 98967723868206) (lf 12819226783) (lf 12819226783)) (node (lf 141302345441489) (lf 882796796832153638) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 95118293049477) (lf 3490135) (lf 8781713156148537688168) (lf 95118293049477)) (node (lf 103915728511117) (lf 117657408552976) (lf 103915728511117) (lf 103915728511117)) (node (lf 972891882010476680) (lf 123157516910646) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 16040911015) (lf 972891879123910736) (lf 16040911015) (lf 16040911015))) (node (node (lf 12013707411) (lf 131954482479139) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 7895981168451274506268) (lf 62126769446929) (lf 62126769446929)) (node (lf 1744981) (lf 140754333794312) (lf 1744981) (lf 1744981)) (node (lf 132507192107185) (lf 78074720927756) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7896026202252887867526) (lf 954857684640038947) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953510069) (lf 819741998700740638) (lf 12953510069) (lf 12953510069)) (node (lf 15101272217) (lf 140754333892628) (lf 15101272217) (lf 15101272217)) (node (lf 2105589) (lf 108861718052886) (lf 2105589) (lf 2105589)))) (node (node (node (lf 10134610055) (lf 3522861) (lf 6494001601647080685604) (lf 10134610055)) (node (lf 1035927981531652258) (lf 8264843985735028801552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 614467) (lf 11677564974) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131))) (node (node (lf 9731956875) (lf 3473761) (lf 9731956875) (lf 9731956875)) (node (lf 61026184060943) (lf 7895981166252251250712) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928820162629) (lf 131954281152576) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 1130534362850115672) (lf 15906726091) (lf 15906726091))) (node (node (lf 99516071190675) (lf 774708756306296856) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080969475564863632) (lf 98966515908636) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9003002017000365523092) (lf 936833944040112140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419117745) (lf 1153011673955860492) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 119307280507017) (lf 12080930868) (lf 119307280507017) (lf 119307280507017)) (node (lf 516123) (lf 8855392005370522796062) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 1098963531296833558) (lf 1827027) (lf 1827027)) (node (lf 17248821441) (lf 108862657576996) (lf 17248821441) (lf 17248821441)))))) (node (node (node (node (node (lf 90117) (lf 3195139) (lf 130852890460196) (lf 90117)) (node (lf 237595) (lf 954863182198366262) (lf 237595) (lf 237595)) (node (lf 1548459) (lf 8855446048566051340318) (lf 1548459) (lf 1548459)) (node (lf 2056403) (lf 11006148635) (lf 2056403) (lf 2056403))) (node (node (lf 13356032135) (lf 3424565) (lf 7969786163542802956324) (lf 13356032135)) (node (lf 2617548809) (lf 6641539514444890226704) (lf 2617548809) (lf 2617548809)) (node (lf 1728707) (lf 117659421818926) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891))) (node (node (lf 11745239183) (lf 3195235) (lf 11745239183) (lf 11745239183)) (node (lf 91277957880799342247591950) (lf 8264925054926368129048) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947084) (lf 14362001484) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129722466349) (lf 1062977065811017832) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 86321931657349) (lf 107212584878104) (lf 86321931657349) (lf 86321931657349)) (node (lf 92487031301390908245950482) (lf 100066027552796) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 65426915254343) (lf 1062934733606715404) (lf 65426915254343) (lf 65426915254343)) (node (lf 9445818464106941382832) (lf 81373390077966) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1335435) (lf 3227913) (lf 114361021104176) (lf 1335435)) (node (lf 990895282651873420) (lf 116561319460940) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362575917) (lf 8855247897879028072492) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 14496784472) (lf 1826911) (lf 1826911))) (node (node (lf 5033287691) (lf 3178821) (lf 1153018272770555942) (lf 5033287691)) (node (lf 7181017131) (lf 6715398548333900709904) (lf 7181017131) (lf 7181017131)) (node (lf 12027736550504384708614) (lf 1008905279020564532) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 6778560549) (lf 1130512371275055172) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175837705) (lf 3285391) (lf 26939175837705) (lf 26939175837705)) (node (lf 131404458745999) (lf 10201169944) (lf 131404458745999) (lf 131404458745999)) (node (lf 62128917192781) (lf 698140414741495816) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584210991) (lf 81372987424776) (lf 7584210991) (lf 7584210991))) (node (node (lf 17044108140563) (lf 954852741669879836) (lf 17044108140563) (lf 17044108140563)) (node (lf 12685058197) (lf 117658213859356) (lf 12685058197) (lf 12685058197)) (node (lf 9076798001593970114710) (lf 972862741193359374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1675403389523623988) (lf 7305649321597894688782) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 9463472261) (lf 3326231) (lf 129755660517446) (lf 9463472261)) (node (lf 417827) (lf 14362632278) (lf 417827) (lf 417827)) (node (lf 4228309039) (lf 1008900880974053420) (lf 4228309039) (lf 4228309039)) (node (lf 12986944728738600517712) (lf 882795697320525860) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 24740957888517) (lf 3539277) (lf 1153052358302613552) (lf 24740957888517)) (node (lf 90673421184014633310388236) (lf 8265006115321614434320) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15637995657) (lf 954863182198439990) (lf 15637995657) (lf 15637995657)) (node (lf 7986864231) (lf 140754334285892) (lf 7986864231) (lf 7986864231))) (node (node (lf 114910844559501) (lf 3449251) (lf 114910844559501) (lf 114910844559501)) (node (lf 62126769446959) (lf 7822131141761518780444) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353681) (lf 1044920334828765192) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129856913489) (lf 8707601867903835865096) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782161559) (lf 1008893184392585246) (lf 118209782161559) (lf 118209782161559)) (node (lf 16577388723) (lf 8264925058224903012382) (lf 16577388723) (lf 16577388723)) (node (lf 123709622509721) (lf 1130511268542185492) (lf 123709622509721) (lf 123709622509721)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1543626759) (lf 3195173) (lf 130857453863016) (lf 1543626759)) (node (lf 8412526040113556504708) (lf 7822104113566684741648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 175926223028284) (lf 8855256906177794457646) (lf 175926223028284) (lf 175926223028284)) (node (lf 1153045214430691536) (lf 1130517866820010022) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 774704907278172292) (lf 3293529) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304812884109) (lf 8264843990133075312664) (lf 130304812884109) (lf 130304812884109)) (node (lf 1663051) (lf 1080969471202000960) (lf 1663051) (lf 1663051)) (node (lf 1908841) (lf 1130533262801600592) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 864770297789153296) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 783712102170083356) (lf 132504104607919) (lf 132504104607919)) (node (lf 102762089264516544363790356) (lf 10403020812) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 141303419363505) (lf 96766418878476) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 48929945346069) (lf 11543273516) (lf 48929945346069) (lf 48929945346069)) (node (lf 1499289) (lf 864777994974527518) (lf 1499289) (lf 1499289)) (node (lf 761931) (lf 792718756635082774) (lf 761931) (lf 761931)) (node (lf 2105561) (lf 135249997512726) (lf 2105561) (lf 2105561))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 96768163708966) (lf 155659)) (node (lf 1269907) (lf 105564055633984) (lf 1269907) (lf 1269907)) (node (lf 1564843) (lf 7084333445201925619756) (lf 1564843) (lf 1564843)) (node (lf 9224371956932425629850) (lf 16845684774) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 9739988966106397196292) (lf 3359035) (lf 8560181053094384680996) (lf 9739988966106397196292)) (node (lf 7046750217) (lf 7822131135164449013776) (lf 7046750217) (lf 7046750217)) (node (lf 11953940561512599404548) (lf 7084369478396991160372) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990819) (lf 972874286937866288) (lf 1990819) (lf 1990819))) (node (node (lf 96217938911367) (lf 3211625) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510351) (lf 8264952076524132401176) (lf 97318524510351) (lf 97318524510351)) (node (lf 16040730767) (lf 117661971955796) (lf 16040730767) (lf 16040730767)) (node (lf 110016382146554406048989228) (lf 1130537662458789992) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136316053) (lf 1080971123154092056) (lf 117110136316053) (lf 117110136316053)) (node (lf 12282388627) (lf 8265006121918684200988) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1130537656284774412) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986896947) (lf 91268994875406) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 130853695766576) (lf 7158066364012550996100)) (node (lf 10551960965571011592206) (lf 1335372) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4094009373) (lf 7822239236948668891180) (lf 4094009373) (lf 4094009373)) (node (lf 778327) (lf 15838961772) (lf 778327) (lf 778327))) (node (node (lf 11476787339) (lf 3293509) (lf 1153049059096592422) (lf 11476787339)) (node (lf 15772000427) (lf 8855220860888101011472) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 8265096207105371308084) (lf 15503909063) (lf 15503909063)) (node (lf 16443613413) (lf 1130522266879852612) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035244958226898321416) (lf 3408241) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8781505959783715651726) (lf 116558433779736) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1513262256791060496) (lf 747682759421771784) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 16175194347) (lf 91268592222216) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238650327059) (lf 10469531676) (lf 30238650327059) (lf 30238650327059)) (node (lf 134702322458773) (lf 6420241643651337650206) (lf 134702322458773) (lf 134702322458773)) (node (lf 53332287348761) (lf 1071941932995690510) (lf 53332287348761) (lf 53332287348761)) (node (lf 16443547829) (lf 9076536752677232869390) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 10000375941) (lf 3375389) (lf 127557308317776) (lf 10000375941)) (node (lf 1466531) (lf 15033172035) (lf 1466531) (lf 1466531)) (node (lf 516143) (lf 8855392013067104190508) (lf 516143) (lf 516143)) (node (lf 1585320401457315920) (lf 1044925283906158628) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 81000834017446539126980612) (lf 3293523) (lf 1153051260267364422) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 963849490866470928) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564237449) (lf 12214435894) (lf 14564237449) (lf 14564237449)) (node (lf 6912794663) (lf 1130531063107223622) (lf 6912794663) (lf 6912794663))) (node (node (lf 7674638247921714299016) (lf 3359103) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7583703085) (lf 86871887822876) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 1071941932593037320) (lf 14430150867) (lf 14430150867)) (node (lf 62129722695729) (lf 8560036922513145774088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 100615985488007) (lf 13087522846) (lf 100615985488007) (lf 100615985488007)) (node (lf 16577388695) (lf 7084360459103108497438) (lf 16577388695) (lf 16577388695)) (node (lf 15101272277) (lf 1130522263658627092) (lf 15101272277) (lf 15101272277)) (node (lf 2023669) (lf 17181081620) (lf 2023669) (lf 2023669)))) (node (node (node (lf 4764917767) (lf 3211559) (lf 135255768875116) (lf 4764917767)) (node (lf 6912598055) (lf 5829873768000938803216) (lf 6912598055) (lf 6912598055)) (node (lf 12953575601) (lf 7896071250339426730030) (lf 12953575601) (lf 12953575601)) (node (lf 876647) (lf 1130531060959739942) (lf 876647) (lf 876647))) (node (node (lf 25840603766799) (lf 3440987) (lf 25840603766799) (lf 25840603766799)) (node (lf 8707709976289488486540) (lf 7084261376612771282968) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 8855392024062220468288) (lf 1925323) (lf 1925323)) (node (lf 16175145189) (lf 1107999867945271376) (lf 16175145189) (lf 16175145189))) (node (node (lf 46731190542357) (lf 963877532305375248) (lf 46731190542357) (lf 46731190542357)) (node (lf 132503030833297) (lf 95667980976156) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 1130494775330652172) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856689) (lf 118756651761676) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1261056275853262868) (lf 95668450983982) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 105565331554456) (lf 105563719991326) (lf 105565331554456) (lf 105565331554456)) (node (lf 680011) (lf 936833944711200790) (lf 680011) (lf 680011)) (node (lf 2056427) (lf 8707610882799672016918) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 127554489745446) (lf 1204357)) (node (lf 10478164998020038606868) (lf 963875879145463872) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1466523) (lf 8264925065921484406828) (lf 1466523) (lf 1466523)) (node (lf 6510321693) (lf 13154607172) (lf 6510321693) (lf 6510321693))) (node (node (lf 84122371432581) (lf 3350935) (lf 8781695104366632828964) (lf 84122371432581)) (node (lf 7046832137) (lf 6641602564839673528336) (lf 7046832137) (lf 7046832137)) (node (lf 14295801989) (lf 100067638165556) (lf 14295801989) (lf 14295801989)) (node (lf 7852597349) (lf 1062946279485440048) (lf 7852597349) (lf 7852597349))) (node (node (lf 6420178585566483398790) (lf 3178861) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 100065759117336) (lf 131403519221927) (lf 131403519221927)) (node (lf 16040648847) (lf 131955757547606) (lf 16040648847) (lf 16040648847)) (node (lf 132507057823917) (lf 1130534364192292972) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 117110136283269) (lf 13087473688) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482805) (lf 1008892084881031196) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 698139315632504846) (lf 119311441649815) (lf 119311441649815)) (node (lf 16309182643) (lf 118756785979406) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 2483101701) (lf 3408145) (lf 114362363281476) (lf 2483101701)) (node (lf 855771350710796430) (lf 963886881576763476) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12685058221) (lf 864785691555921964) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 16375832692) (lf 1843423) (lf 1843423))) (node (node (lf 15944059559947) (lf 3227975) (lf 8707800048277673082928) (lf 15944059559947)) (node (lf 1417261) (lf 98965710602256) (lf 1417261) (lf 1417261)) (node (lf 14027382981) (lf 117659824472116) (lf 14027382981) (lf 14027382981)) (node (lf 16443547813) (lf 1130533261996294212) (lf 16443547813) (lf 16443547813))) (node (node (lf 79724190736521) (lf 3277173) (lf 79724190736521) (lf 79724190736521)) (node (lf 3288719405) (lf 8855446045267516456984) (lf 3288719405) (lf 3288719405)) (node (lf 1974481) (lf 882790748243132424) (lf 1974481) (lf 1974481)) (node (lf 16175194287) (lf 127552476479496) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546404981246148614) (lf 878297595452440606) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633258007) (lf 7822194193255813709854) (lf 65424633258007) (lf 65424633258007)) (node (lf 1549291054346977304) (lf 698140415546802196) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 2023543) (lf 1153018271159943182) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221666949) (lf 3490077) (lf 135253889826896) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 16107044931) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953575583) (lf 8855446056262632734764) (lf 12953575583) (lf 12953575583)) (node (lf 123709890961617) (lf 140748495478820) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 86321394720901) (lf 3359063) (lf 1153049061915164752) (lf 86321394720901)) (node (lf 103915728511141) (lf 8855391997673941401616) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638077577) (lf 8855401025763917086774) (lf 15638077577) (lf 15638077577)) (node (lf 15638257831) (lf 1130537660177088582) (lf 15638257831) (lf 15638257831))) (node (node (lf 1204243) (lf 3473791) (lf 1204243) (lf 1204243)) (node (lf 4362477585) (lf 7084324429206577840156) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 1107970729612066824) (lf 14430134419) (lf 14430134419)) (node (lf 132507192107241) (lf 8560262102494514708488) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 6715326495144419672198) (lf 864785697394393132) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505322663) (lf 8855247890182446678046) (lf 135802505322663) (lf 135802505322663)) (node (lf 14564368537) (lf 1098963531162615828) (lf 14564368537) (lf 14564368537)) (node (lf 2023657) (lf 90170020102166) (lf 2023657) (lf 2023657)))) (node (node (node (lf 10134560903) (lf 3375405) (lf 135256305746036) (lf 10134560903)) (node (lf 127005875364007) (lf 7084252365015470014480) (lf 127005875364007) (lf 127005875364007)) (node (lf 1153027620231151792) (lf 954858784151928878) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1892581) (lf 1130534359494672422) (lf 1892581) (lf 1892581))) (node (node (lf 9961448974183116652550) (lf 3375457) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189349415) (lf 86871619387416) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535388921869) (lf 117660629778496) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449960523) (lf 1130531064315183192) (lf 7449960523) (lf 7449960523))) (node (node (lf 83418980732527781374738436) (lf 13087408144) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1080961229026328720) (lf 7896017197248293535772) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8117540287063797563540) (lf 1130511268005314572) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 141303419314385) (lf 17181016076) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10268893333) (lf 98961147199523) (lf 10268893333) (lf 10268893333)) (node (lf 499739) (lf 1080950779504328734) (lf 499739) (lf 499739)) (node (lf 1810635) (lf 1044920335768289302) (lf 1810635) (lf 1810635)) (node (lf 1720439936224313406) (lf 91270471270436) (lf 1720439936224313406) (lf 1720439936224313406))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 135251071254566) (lf 1204359)) (node (lf 121506572181645) (lf 13087801408) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056347) (lf 7084360466799689891884) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 16845946950) (lf 15101305045) (lf 15101305045))) (node (node (lf 684626317392527492) (lf 3473729) (lf 1153056755543883812) (lf 684626317392527492)) (node (lf 1333122667527831560) (lf 7822194185559232315408) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1468229559387742274) (lf 8855301945472603127860) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7315693637) (lf 1130538758212337712) (lf 7315693637) (lf 7315693637))) (node (node (lf 44531361898509) (lf 3342701) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971431) (lf 8265006119719660945432) (lf 131403384971431) (lf 131403384971431)) (node (lf 1071978771065159822) (lf 698136016694919176) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 131957302050988) (lf 140754334629998) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 7822230218758660702340) (lf 810737553593761820) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11363716799950764785700) (lf 8265096193911231774748) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 8191327264458147414166) (lf 1130494775464869902) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1675403390463279156) (lf 135249460641806) (lf 1675403390463279156) (lf 1675403390463279156)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 134153572876356) (lf 4630618117)) (node (lf 8191210140077751713934) (lf 14228676692) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4362592311) (lf 8855301941074556616748) (lf 4362592311) (lf 4362592311)) (node (lf 1826975) (lf 2097307) (lf 1826975) (lf 1826975))) (node (node (lf 24740152582149) (lf 3244363) (lf 8707908134668730171440) (lf 24740152582149)) (node (lf 59926672416781) (lf 7896026197850478526480) (lf 59926672416781) (lf 59926672416781)) (node (lf 14564335815) (lf 7822284278442500816950) (lf 14564335815) (lf 14564335815)) (node (lf 7449944167) (lf 1130537660042870852) (lf 7449944167) (lf 7449944167))) (node (node (lf 114908697059465) (lf 3252619) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362477615) (lf 6420178592157042720796) (lf 4362477615) (lf 4362477615)) (node (lf 16174948497) (lf 936833943771676680) (lf 16174948497) (lf 16174948497)) (node (lf 1974385) (lf 6125057697579801018376) (lf 1974385) (lf 1974385))) (node (node (lf 87421443301511) (lf 107212987531294) (lf 87421443301511) (lf 87421443301511)) (node (lf 11437512784544503578646) (lf 94568603549726) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564384981) (lf 747682760227078164) (lf 14564384981) (lf 14564384981)) (node (lf 7986798647) (lf 91269397528596) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1006706695) (lf 3440927) (lf 134154915053656) (lf 1006706695)) (node (lf 810742502000967812) (lf 6346364587667236257808) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 864796144030826654) (lf 7084369475098456277038) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 1130511269750145062) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 6346382602072256233604) (lf 3539287) (lf 1153051262549065832) (lf 6346382602072256233604)) (node (lf 130304007577741) (lf 8855446040869469945872) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476048404616) (lf 131953610063926) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 16577781959) (lf 1130522267685158992) (lf 16577781959) (lf 16577781959))) (node (node (lf 14161191059) (lf 734172510832263184) (lf 14161191059) (lf 14161191059)) (node (lf 106114751783085) (lf 8855211860285916020764) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327403610181) (lf 698136016963354636) (lf 64327403610181) (lf 64327403610181)) (node (lf 141303419363561) (lf 6051171644292049518604) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 7896026205551489900678) (lf 963864884028997667) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282405017) (lf 7822239229252087496734) (lf 12282405017) (lf 12282405017)) (node (lf 15101272217) (lf 10403102742) (lf 15101272217) (lf 15101272217)) (node (lf 16443580633) (lf 118757322850326) (lf 16443580633) (lf 16443580633)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 7969741127546529169444) (lf 11208351879)) (node (lf 1035923583015338118) (lf 8855139796094808195088) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 680003) (lf 7896161322331974303790) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 140748629696550) (lf 1925351) (lf 1925351))) (node (node (lf 87420906365063) (lf 3490145) (lf 87420906365063) (lf 87420906365063)) (node (lf 61026049810447) (lf 94568200896536) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535388872717) (lf 963886874261880908) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1098997066737025112) (lf 16040943819) (lf 16040943819))) (node (node (lf 117108257235091) (lf 878297595049787416) (lf 117108257235091) (lf 117108257235091)) (node (lf 3691421747) (lf 7084369465202851627036) (lf 3691421747) (lf 3691421747)) (node (lf 9003002018649834291348) (lf 1130517865075179532) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445818464107210014928) (lf 1153012773467504652) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10268876937) (lf 12080144436) (lf 10268876937) (lf 10268876937)) (node (lf 417835) (lf 116558836432926) (lf 417835) (lf 417835)) (node (lf 1827019) (lf 1130537656955863062) (lf 1827019) (lf 1827019)) (node (lf 141303419248833) (lf 114360215797796) (lf 141303419248833) (lf 141303419248833)))))) (node (node (node (node (node (lf 155653) (lf 3219847) (lf 134151425392676) (lf 155653)) (node (lf 253979) (lf 12215148598) (lf 253979) (lf 253979)) (node (lf 1548443) (lf 123155906297886) (lf 1548443) (lf 1548443)) (node (lf 1728667) (lf 11007123492) (lf 1728667) (lf 1728667))) (node (node (lf 7305658333200028598407) (lf 3359031) (lf 8560081973902582349860) (lf 7305658333200028598407)) (node (lf 7046750245) (lf 6715326490739862650896) (lf 7046750245) (lf 7046750245)) (node (lf 1613893) (lf 8855446057362144362542) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 1130512369932877872) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911371) (lf 3309923) (lf 96217938911371) (lf 96217938911371)) (node (lf 91277957943850287122169870) (lf 8855220865286147522584) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 16040730827) (lf 15033172044) (lf 16040730827) (lf 16040730827)) (node (lf 59930162339885) (lf 1130533264412213352) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339658901) (lf 954852741401444376) (lf 99516339658901) (lf 99516339658901)) (node (lf 12282405043) (lf 864776895462899740) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130533258238197772) (lf 48934106488855) (lf 48934106488855)) (node (lf 9445818463007429755056) (lf 82472901722126) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 1597579) (lf 3260681) (lf 118759067680816) (lf 1597579)) (node (lf 8117414155484147122316) (lf 117660831105100) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575901) (lf 98967589650476) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 16846094424) (lf 6510338135) (lf 6510338135))) (node (node (lf 9597722763) (lf 3195205) (lf 8707800042780114944038) (lf 9597722763)) (node (lf 7181033515) (lf 7084333429808762830864) (lf 7181033515) (lf 7181033515)) (node (lf 1761479) (lf 1080962874132234292) (lf 1761479) (lf 1761479)) (node (lf 15906709733) (lf 936856485035114564) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361882121) (lf 3309935) (lf 44531361882121) (lf 44531361882121)) (node (lf 7010555477762724118670) (lf 7896161310237346398232) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 53331750395921) (lf 10402988040) (lf 53331750395921) (lf 53331750395921)) (node (lf 7449960495) (lf 82472499068936) (lf 7449960495) (lf 7449960495))) (node (node (lf 30238650343447) (lf 963856087935901724) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148056213) (lf 8855446047466539712540) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 1044920335231418382) (lf 1777753) (lf 1777753)) (node (lf 16443662549) (lf 7969732108252646506510) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 10000343173) (lf 3375385) (lf 135253218738246) (lf 10000343173)) (node (lf 1351843) (lf 14362001475) (lf 1351843) (lf 1351843)) (node (lf 4228309023) (lf 1080958476085723180) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 891802896575283236) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932933) (lf 3178833) (lf 1153056756349190192) (lf 42333143932933)) (node (lf 90673421238059478307651596) (lf 8855301925681393827856) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638077637) (lf 963870381587398710) (lf 15638077637) (lf 15638077637)) (node (lf 7449927751) (lf 1130517868967493702) (lf 7449927751) (lf 7449927751))) (node (node (lf 114910844559497) (lf 3187075) (lf 114910844559497) (lf 114910844559497)) (node (lf 62125695688721) (lf 7895918118056491204636) (lf 62125695688721) (lf 62125695688721)) (node (lf 1728595) (lf 1130531058946473992) (lf 1728595) (lf 1728595)) (node (lf 62129856913457) (lf 1153011673687425032) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488019) (lf 1080971123556745246) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292327) (lf 8855220868584682405918) (lf 12819292327) (lf 12819292327)) (node (lf 1777879) (lf 1130512368053829652) (lf 1777879) (lf 1777879)) (node (lf 16577650871) (lf 129752305074196) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2617368583) (lf 3260709) (lf 135255500439656) (lf 2617368583)) (node (lf 1368103) (lf 7895891089861657165840) (lf 1368103) (lf 1368103)) (node (lf 1441187619047702576) (lf 100067235512366) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 972868789379727398) (lf 843877) (lf 843877))) (node (node (lf 774704907479523460) (lf 3342681) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 6936768500368374268044) (lf 8855139800492854706200) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7181279307) (lf 12885524544) (lf 7181279307) (lf 7181279307)) (node (lf 1621357445551800420) (lf 1071971070926241872) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 46731190509587) (lf 89619861962768) (lf 46731190509587) (lf 46731190509587)) (node (lf 132503030849681) (lf 7822203199355556839452) (lf 132503030849681) (lf 132503030849681)) (node (lf 102762974726248130400632852) (lf 16845471756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507191877809) (lf 107761535320076) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 48929945346057) (lf 13087637548) (lf 48929945346057) (lf 48929945346057)) (node (lf 1581237) (lf 7822284265248361283614) (lf 1581237) (lf 1581237)) (node (lf 761883) (lf 1130500273559961622) (lf 761883) (lf 761883)) (node (lf 1908953) (lf 17181098006) (lf 1908953) (lf 1908953))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293443) (lf 107763280150566) (lf 77978150488493595035746308)) (node (lf 1269899) (lf 105558217089088) (lf 1269899) (lf 1269899)) (node (lf 1564827) (lf 783720898263105580) (lf 1564827) (lf 1564827)) (node (lf 1810525) (lf 11812429872) (lf 1810525) (lf 1810525))) (node (node (lf 84122371432583) (lf 3391803) (lf 1153030367264423972) (lf 84122371432583)) (node (lf 3288637449) (lf 8855148803294062952464) (lf 3288637449) (lf 3288637449)) (node (lf 11953940565910645915652) (lf 819754093328646196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8929278100447367282850) (lf 1130522265537675312) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221931) (lf 98966247473176) (lf 131403519221931) (lf 131403519221931)) (node (lf 16040681671) (lf 123159530176596) (lf 16040681671) (lf 16040681671)) (node (lf 13429734148749316948012) (lf 1108013062084804712) (lf 13429734148749316948012) (lf 13429734148749316948012))) (node (node (lf 99516339626117) (lf 10200834072) (lf 99516339626117) (lf 99516339626117)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 103366625961301253300994070) (lf 1107970729880502284) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16443662547) (lf 96766553096206) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 1089541) (lf 3244303) (lf 135251742343216) (lf 1089541)) (node (lf 10551960982613777399830) (lf 622659) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953559221) (lf 7896026213243641315372) (lf 12953559221) (lf 12953559221)) (node (lf 6376054815) (lf 16846258284) (lf 6376054815) (lf 6376054815))) (node (node (lf 13624270987) (lf 3342661) (lf 1153051258119880742) (lf 13624270987)) (node (lf 11745452171) (lf 95667175669776) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 116560312827956) (lf 14430036103) (lf 14430036103)) (node (lf 15906676933) (lf 1044942876092203076) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389090457605750796) (lf 3457393) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8781505959783715618958) (lf 8265105198911463276568) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1513271052884082704) (lf 1130494775062216712) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 132507192090799) (lf 96766150443016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47830836371475) (lf 13087506460) (lf 47830836371475) (lf 47830836371475)) (node (lf 9002857884217955877012) (lf 6641602572536254922782) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287332377) (lf 1130534357884059662) (lf 53332287332377) (lf 53332287332377)) (node (lf 16443416757) (lf 1153011674090078222) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 11074117765) (lf 3391773) (lf 129756331606096) (lf 11074117765)) (node (lf 1351717) (lf 15033983072) (lf 1351717) (lf 1351717)) (node (lf 516127) (lf 116559775957036) (lf 516127) (lf 516127)) (node (lf 1585320401323098192) (lf 1062939682415673380) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 86321394720907) (lf 3375445) (lf 1153040265822011472) (lf 86321394720907)) (node (lf 95119232770189) (lf 1008885487811264528) (lf 95119232770189) (lf 95119232770189)) (node (lf 15637979273) (lf 7896161326730020814902) (lf 15637979273) (lf 15637979273)) (node (lf 16040927463) (lf 1130533262130511942) (lf 16040927463) (lf 16040927463))) (node (node (lf 936845489248256140) (lf 3383707) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 35737416605713) (lf 6420241642551826022428) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309199059) (lf 1130534357481406472) (lf 16309199059) (lf 16309199059)) (node (lf 62129722499121) (lf 1153012773199069192) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 118208171532423) (lf 783720904101576748) (lf 118208171532423) (lf 118208171532423)) (node (lf 100617327796375) (lf 810734799445983262) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272277) (lf 1044920335634071572) (lf 15101272277) (lf 15101272277)) (node (lf 17249001705) (lf 7231862348601457147924) (lf 17249001705) (lf 17249001705)))) (node (node (node (lf 4765048839) (lf 3309863) (lf 17181802604) (lf 4765048839)) (node (lf 3691307015) (lf 6346382602065745772560) (lf 3691307015) (lf 3691307015)) (node (lf 17248559295) (lf 8265006131814288850990) (lf 17248559295) (lf 17248559295)) (node (lf 942183) (lf 1062940781927301158) (lf 942183) (lf 942183))) (node (node (lf 25840603750411) (lf 3490139) (lf 25840603750411) (lf 25840603750411)) (node (lf 8707709974640019669132) (lf 711652309108768792) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 116561118134336) (lf 1663115) (lf 1663115)) (node (lf 1908965) (lf 1130538760359821392) (lf 1908965) (lf 1908965))) (node (node (lf 46732801155093) (lf 1080971122617221136) (lf 46732801155093) (lf 46732801155093)) (node (lf 132504104607889) (lf 6715425576528734748700) (lf 132504104607889) (lf 132504104607889)) (node (lf 134705007206597) (lf 792718755963994124) (lf 134705007206597) (lf 134705007206597)) (node (lf 141303419347153) (lf 127552744914956) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1261056275853262856) (lf 963877534318641198) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 516157) (lf 954849988058906654) (lf 516157) (lf 516157)) (node (lf 12765570287955020955674) (lf 1130517865746268182) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 210014640652350) (lf 8707655918795945803798) (lf 210014640652350) (lf 210014640652350))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 129753513033766) (lf 1335429)) (node (lf 10478164998020038606860) (lf 963877535526600768) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056371) (lf 8855220876281263800364) (lf 2056371) (lf 2056371)) (node (lf 6241820749) (lf 16845930564) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731907717) (lf 3375425) (lf 1153049058962374692) (lf 9731907717)) (node (lf 1333091880531165192) (lf 6715389541134645952528) (lf 1333091880531165192) (lf 1333091880531165192)) (node (lf 15369543813) (lf 864790089602433076) (lf 15369543813) (lf 15369543813)) (node (lf 7047258181) (lf 1130533260654116912) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3195245) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 864774696439644184) (lf 105015240155279) (lf 105015240155279)) (node (lf 1071978771065159878) (lf 131956428636256) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 131957302051044) (lf 1130537662727225452) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 6641530511650192507012) (lf 711654507528044572) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 29140480991253) (lf 1080949679992700956) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804116164759) (lf 10403037198) (lf 135804116164759) (lf 135804116164759)) (node (lf 9224480056519836713138) (lf 127552879132686) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 4630585349) (lf 3457297) (lf 118760409858116) (lf 4630585349)) (node (lf 999886538786652302) (lf 1080980471888609364) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12685058205) (lf 7822284272944942678060) (lf 12685058205) (lf 12685058205)) (node (lf 15101321375) (lf 16846323828) (lf 15101321375) (lf 15101321375))) (node (node (lf 24740152582155) (lf 3260743) (lf 8781587024572645507120) (lf 24740152582155)) (node (lf 26941055131685) (lf 7084369458605781860368) (lf 26941055131685) (lf 26941055131685)) (node (lf 14564253893) (lf 123157382692916) (lf 14564253893) (lf 14564253893)) (node (lf 15369543845) (lf 1071964473856475204) (lf 15369543845) (lf 15369543845))) (node (node (lf 97316511015053) (lf 3309941) (lf 97316511015053) (lf 97316511015053)) (node (lf 35737416622125) (lf 123155503644696) (lf 35737416622125) (lf 35737416622125)) (node (lf 1712273) (lf 1130511267736879112) (lf 1712273) (lf 1712273)) (node (lf 16040943791) (lf 129751499767816) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 864780749256523806) (lf 87421443301523) (lf 87421443301523)) (node (lf 65424633159703) (lf 7895981169550786134046) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960920) (lf 1130485979774369812) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 7986896983) (lf 82473304375316) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 13221798021) (lf 3522845) (lf 17181573200) (lf 13221798021)) (node (lf 99517413499013) (lf 16107724912) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292335) (lf 123156845821996) (lf 12819292335) (lf 12819292335)) (node (lf 141302345474265) (lf 792724804284579878) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 95117487743109) (lf 3408215) (lf 8781713142954398154832) (lf 95117487743109)) (node (lf 97318390243469) (lf 116557896908816) (lf 97318390243469) (lf 97318390243469)) (node (lf 15638143113) (lf 117659958689846) (lf 15638143113) (lf 15638143113)) (node (lf 16577847527) (lf 1130538759688732742) (lf 16577847527) (lf 16577847527))) (node (node (lf 1543675923) (lf 3506559) (lf 1543675923) (lf 1543675923)) (node (lf 7583834161) (lf 774704902915325980) (lf 7583834161) (lf 7583834161)) (node (lf 16309182611) (lf 1130538755527983112) (lf 16309182611) (lf 16309182611)) (node (lf 141303419363565) (lf 1153049057083326472) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7895918115861830975622) (lf 94568939356204) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 135801968320663) (lf 98966650126366) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368537) (lf 1130537656821645332) (lf 14564368537) (lf 14564368537)) (node (lf 2023641) (lf 91269531746326) (lf 2023641) (lf 2023641)))) (node (node (node (lf 11208302727) (lf 3391789) (lf 17181868148) (lf 11208302727)) (node (lf 127005338427527) (lf 702640711807500304) (lf 127005338427527) (lf 127005338427527)) (node (lf 565315) (lf 963865983540887598) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 1098969578946330662) (lf 1925349) (lf 1925349))) (node (node (lf 9961448981879765196806) (lf 3408225) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 26941189316623) (lf 774702703892070424) (lf 26941189316623) (lf 26941189316623)) (node (lf 42336231399437) (lf 8855446067257749012544) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449960491) (lf 1130533263338471512) (lf 7449960491) (lf 7449960491))) (node (node (lf 83418980840614172431630340) (lf 734172511369134104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8855301943827497320592) (lf 8264952078723155656732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 9003002018649834406036) (lf 891797947766325260) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419314353) (lf 7231862344203410636812) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 119307280507029) (lf 98966985867316) (lf 119307280507029) (lf 119307280507029)) (node (lf 516147) (lf 10603823134) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 1130533258909286422) (lf 2056413) (lf 2056413)) (node (lf 17248952545) (lf 96768029491236) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1335431) (lf 3490055) (lf 17181229094) (lf 1335431)) (node (lf 846763051944411276) (lf 116553870311459) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9224227824150015983770) (lf 810742496027377708) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101304989) (lf 13959913552) (lf 15101304989) (lf 15101304989))) (node (node (lf 1138699) (lf 3506497) (lf 7969786164642314584102) (lf 1138699)) (node (lf 1400875) (lf 7895981161854204739600) (lf 1400875) (lf 1400875)) (node (lf 1468220762288046086) (lf 105565196386356) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 7315693605) (lf 140749300785200) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854089) (lf 3162479) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 105563317338136) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071978771065127054) (lf 1130481580922486792) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 130307833233580) (lf 140754334679156) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 7822230220957683957892) (lf 819740898585133084) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170917) (lf 8855392004271011168284) (lf 12148170917) (lf 12148170917)) (node (lf 9076798002144061571222) (lf 792718756098211854) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1675403390463148084) (lf 17181032462) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 2483200005) (lf 3277077) (lf 135253084520516) (lf 2483200005)) (node (lf 303139) (lf 1008923970718318659) (lf 303139) (lf 303139)) (node (lf 4362592303) (lf 105564659515436) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 2097403) (lf 1843297) (lf 1843297))) (node (node (lf 24740957921293) (lf 3293515) (lf 8781695110963702595632) (lf 24740957921293)) (node (lf 59926403915789) (lf 100065222246416) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638077639) (lf 7896071254737473241142) (lf 15638077639) (lf 15638077639)) (node (lf 7986815079) (lf 1107993270875504708) (lf 7986815079) (lf 7986815079))) (node (node (lf 114910844559503) (lf 3277175) (lf 114910844559503) (lf 114910844559503)) (node (lf 3288719377) (lf 6715326497336932417564) (lf 3288719377) (lf 3288719377)) (node (lf 16175079633) (lf 1130517864806744072) (lf 16175079633) (lf 16175079633)) (node (lf 62129856946281) (lf 6493992579054663139336) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615985504407) (lf 954849988058832926) (lf 100615985504407) (lf 100615985504407)) (node (lf 93696104730988573316399126) (lf 7084333437505344225310) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441764505) (lf 1130494775867523092) (lf 119311441764505) (lf 119311441764505)) (node (lf 7986667575) (lf 96766955749396) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1543577607) (lf 3473695) (lf 135254426697816) (lf 1543577607)) (node (lf 1026919682631049378) (lf 6715299469142098378768) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 819750794793762862) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 891803996086911014) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 702640716170477700) (lf 3178841) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 103915460010125) (lf 123154966773776) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044953874094915720) (lf 954868679756578880) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 16577781927) (lf 1044949473161969744) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013723795) (lf 878287698908119056) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526737) (lf 94568469331996) (lf 97318524526737) (lf 97318524526737)) (node (lf 48933972254741) (lf 1130481581190922252) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192074449) (lf 6051198665889813790732) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026205551422750854) (lf 1080958479508570156) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1499317) (lf 8264961087021922041886) (lf 1499317) (lf 1499317)) (node (lf 1777817) (lf 738675561106538518) (lf 1777817) (lf 1777817)) (node (lf 2007273) (lf 127553416003606) (lf 2007273) (lf 2007273)))) (node (node (node (lf 13355835527) (lf 3457327) (lf 8707610890496253411364) (lf 13355835527)) (node (lf 1035927981061849222) (lf 85771570872336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 8855392014166615818286) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 140754334040102) (lf 1990887) (lf 1990887))) (node (node (lf 9731956871) (lf 3514795) (lf 9731956871) (lf 9731956871)) (node (lf 61026049777679) (lf 6715398552731947221016) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 1080980466318344268) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1130537661385048152) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 99516339626131) (lf 810737553325326360) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187603) (lf 819740899189112860) (lf 3557187603) (lf 3557187603)) (node (lf 1761367) (lf 972862741059141644) (lf 1761367) (lf 1761367)) (node (lf 9445818464107210014896) (lf 8707800028486463782924) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14563877001) (lf 13087703092) (lf 14563877001) (lf 14563877001)) (node (lf 11584834534455200006170) (lf 8265105202209998159902) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 2056415) (lf 1107970730551590934) (lf 2056415) (lf 2056415)) (node (lf 141303352131776) (lf 118758262374436) (lf 141303352131776) (lf 141303352131776)))))) (node (node (node (node (node (lf 286727) (lf 3227907) (lf 135250937036836) (lf 286727)) (node (lf 1286299) (lf 12214362166) (lf 1286299) (lf 1286299)) (node (lf 2056381) (lf 131951999451166) (lf 2056381) (lf 2056381)) (node (lf 2056395) (lf 16845668388) (lf 2056395) (lf 2056395))) (node (node (lf 1122313) (lf 3408183) (lf 8707745998485074772004) (lf 1122313)) (node (lf 3288653833) (lf 7084261372214724771856) (lf 3288653833) (lf 3288653833)) (node (lf 11953940565911115702338) (lf 123156980039726) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1925283) (lf 936845489918836784) (lf 1925283) (lf 1925283))) (node (node (lf 10671480971) (lf 3342691) (lf 10671480971) (lf 10671480971)) (node (lf 91277957943850287122137102) (lf 95667712540696) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 16040730823) (lf 16107044940) (lf 16040730823) (lf 16040730823)) (node (lf 13429734148749317144652) (lf 1071984265065775208) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108525703317) (lf 954870333587488792) (lf 117108525703317) (lf 117108525703317)) (node (lf 12148170899) (lf 7822284264148849655836) (lf 12148170899) (lf 12148170899)) (node (lf 65426915254295) (lf 1071941932861472780) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913395) (lf 6051207674188580175886) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 1335443) (lf 3326217) (lf 127555160834096) (lf 1335443)) (node (lf 1302559) (lf 123151745384483) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 7084369473998944649260) (lf 4094074925) (lf 4094074925)) (node (lf 794719) (lf 15570526312) (lf 794719) (lf 794719))) (node (node (lf 11476770955) (lf 3227973) (lf 1153035864956862502) (lf 11476770955)) (node (lf 11745468587) (lf 783705505100316688) (lf 11745468587) (lf 11745468587)) (node (lf 1892551) (lf 12080218164) (lf 1892551) (lf 1892551)) (node (lf 15638241477) (lf 1130517868833275972) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 3342703) (lf 44533509398541) (lf 44533509398541)) (node (lf 8781505959783715651750) (lf 8265096191712208519192) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418129) (lf 16845438984) (lf 62127843418129) (lf 62127843418129)) (node (lf 7449927727) (lf 8707538817509052563464) (lf 7449927727) (lf 7449927727))) (node (node (lf 47830836387863) (lf 1080971123422527516) (lf 47830836387863) (lf 47830836387863)) (node (lf 16443154597) (lf 123155772080156) (lf 16443154597) (lf 16443154597)) (node (lf 53332287348821) (lf 1130531059349127182) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443662517) (lf 8560027918612425900046) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 17181491270) (lf 11074084997)) (node (lf 1368227) (lf 14362894422) (lf 1368227) (lf 1368227)) (node (lf 516151) (lf 11543347244) (lf 516151) (lf 516151)) (node (lf 1585320401457348696) (lf 1130512369127571492) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 42334217674757) (lf 3211601) (lf 1153051260133146692) (lf 42334217674757)) (node (lf 90673421238059478307602444) (lf 105562780467216) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027366537) (lf 1008906378532192310) (lf 14027366537) (lf 14027366537)) (node (lf 7986798663) (lf 1130522267014070342) (lf 7986798663) (lf 7986798663))) (node (node (lf 792713258540826760) (lf 3219847) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 4362477613) (lf 8264852999531353325596) (lf 4362477613) (lf 4362477613)) (node (lf 5839167571) (lf 1062934733338279944) (lf 5839167571) (lf 5839167571)) (node (lf 62129856716849) (lf 6494001586253917896712) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532435) (lf 10940039198) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282290327) (lf 95668115193886) (lf 12282290327) (lf 12282290327)) (node (lf 14564384921) (lf 1130517865612050452) (lf 14564384921) (lf 14564384921)) (node (lf 1112522164304265398) (lf 134150351650836) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 4764852231) (lf 3309861) (lf 17181769832) (lf 4764852231)) (node (lf 3691372583) (lf 8855121781696298680336) (lf 3691372583) (lf 3691372583)) (node (lf 175926223028272) (lf 864786791067549742) (lf 175926223028272) (lf 175926223028272)) (node (lf 876645) (lf 1130522264866586662) (lf 876645) (lf 876645))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 8707709976289488486564) (lf 85772107743256) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5167996939) (lf 7896161332227578953792) (lf 5167996939) (lf 5167996939)) (node (lf 16175145191) (lf 1130534362313244752) (lf 16175145191) (lf 16175145191))) (node (node (lf 15944596496389) (lf 107212048007184) (lf 15944596496389) (lf 15944596496389)) (node (lf 106114751766673) (lf 7895990175650529263644) (lf 106114751766673) (lf 106114751766673)) (node (lf 134704470319301) (lf 738675560435449868) (lf 134704470319301) (lf 134704470319301)) (node (lf 141303419347177) (lf 108861046964236) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 48929945329673) (lf 864786790262095907) (lf 48929945329673) (lf 48929945329673)) (node (lf 1482905) (lf 7896071241543333707806) (lf 1482905) (lf 1482905)) (node (lf 778315) (lf 882790749182656534) (lf 778315) (lf 778315)) (node (lf 1153056760913527000) (lf 8707601875600417259542) (lf 1153056760913527000) (lf 1153056760913527000))))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 114360350015526) (lf 1106053)) (node (lf 10478020865789331144716) (lf 963875879145439267) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 2056383) (lf 7822203208151649861676) (lf 2056383) (lf 2056383)) (node (lf 6510321749) (lf 16845766704) (lf 6510321749) (lf 6510321749))) (node (node (lf 9731907719) (lf 3473723) (lf 8560262117887677497380) (lf 9731907719)) (node (lf 7046832165) (lf 86871082516496) (lf 7046832165) (lf 7046832165)) (node (lf 97926681115943859833552900) (lf 8264961099116549947444) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876069) (lf 1044931880975925296) (lf 1876069) (lf 1876069))) (node (node (lf 11745222791) (lf 3260777) (lf 11745222791) (lf 11745222791)) (node (lf 105015240155303) (lf 819738700165857304) (lf 105015240155303) (lf 105015240155303)) (node (lf 13624729743) (lf 131955623329876) (lf 13624729743) (lf 13624729743)) (node (lf 13429734148748914294828) (lf 140754334580840) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 117108525670533) (lf 10939990040) (lf 117108525670533) (lf 117108525670533)) (node (lf 16308920467) (lf 954848888547278876) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151126) (lf 140747891376140) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880275) (lf 107761669537806) (lf 16577880275) (lf 16577880275)))) (node (node (node (lf 872488965) (lf 3326223) (lf 17181311024) (lf 872488965)) (node (lf 10551960982613777399822) (lf 1597516) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953559213) (lf 8855256905078282829868) (lf 12953559213) (lf 12953559213)) (node (lf 778271) (lf 15973179502) (lf 778271) (lf 778271))) (node (node (lf 7453250302387237781643) (lf 3162439) (lf 1153030368069730352) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 7084360451406527102992) (lf 15772016811) (lf 15772016811)) (node (lf 15503909063) (lf 8265105214304626065460) (lf 15503909063) (lf 15503909063)) (node (lf 15906676901) (lf 1130531062973005892) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750792) (lf 3482023) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 8781505959233624260750) (lf 8855401009271242670104) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1513271053890756624) (lf 792718755695558664) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16175194343) (lf 114358336749576) (lf 16175194343) (lf 16175194343))) (node (node (lf 30238650327047) (lf 774708756708950046) (lf 30238650327047) (lf 30238650327047)) (node (lf 1499191) (lf 7084324430306089467934) (lf 1499191) (lf 1499191)) (node (lf 1549291054346977364) (lf 1098963530759962638) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 134705544077493) (lf 7674593210272011567118) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 13221601413) (lf 3440925) (lf 130855843250256) (lf 13221601413)) (node (lf 3557138469) (lf 16107044899) (lf 3557138469) (lf 3557138469)) (node (lf 12953575607) (lf 8855401020266358947884) (lf 12953575607) (lf 12953575607)) (node (lf 123710025179345) (lf 1071946881670430756) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 95117487743115) (lf 3391829) (lf 8707908152260916215888) (lf 95117487743115)) (node (lf 130303739125925) (lf 1080943082922934288) (lf 130303739125925) (lf 130303739125925)) (node (lf 15638143185) (lf 116560447045686) (lf 15638143185) (lf 15638143185)) (node (lf 16577798375) (lf 1071965573368102982) (lf 16577798375) (lf 16577798375))) (node (node (lf 936845489248256136) (lf 3408255) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 62126769446957) (lf 6641602571436743295004) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 1098963530357309448) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 8560081958509419560968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782210711) (lf 878297596391964716) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968418983) (lf 7822230222052832739358) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622493337) (lf 1130531059751780372) (lf 123709622493337) (lf 123709622493337)) (node (lf 2105591) (lf 8560027921910960783380) (lf 2105591) (lf 2105591)))) (node (node (node (lf 79187223900077411688054791) (lf 3326247) (lf 135255903092846) (lf 79187223900077411688054791)) (node (lf 88859811120685952352403462) (lf 6420169578360718196752) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953559217) (lf 8855301942174068244526) (lf 12953559217) (lf 12953559217)) (node (lf 942187) (lf 1130533259983028262) (lf 942187) (lf 942187))) (node (node (lf 25840603750407) (lf 3539291) (lf 25840603750407) (lf 25840603750407)) (node (lf 8707709976289488437388) (lf 8264852997332330070040) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 44535388921925) (lf 8265105220901695832128) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974505) (lf 140754334384208) (lf 1974505) (lf 1974505))) (node (node (lf 29139004465157) (lf 10939924496) (lf 29139004465157) (lf 29139004465157)) (node (lf 864788446912544912) (lf 810733699934355484) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 121510330671253) (lf 1130500272888872972) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303419347121) (lf 129751768203276) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1261056275853246472) (lf 11678277678) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 499763) (lf 963857187447865374) (lf 499763) (lf 499763)) (node (lf 1827037) (lf 972862741730230294) (lf 1827037) (lf 1827037)) (node (lf 210014640521278) (lf 8707908120375079010326) (lf 210014640521278) (lf 210014640521278))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 130853024677926) (lf 1597573)) (node (lf 85837127663780156267462668) (lf 12886237248) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1400987) (lf 95669054717996) (lf 1400987) (lf 1400987)) (node (lf 6241820701) (lf 13288128539) (lf 6241820701) (lf 6241820701))) (node (node (lf 10268778629) (lf 3408193) (lf 1153051257985663012) (lf 10268778629)) (node (lf 1333122667527847972) (lf 7084324422609508073488) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1026937276495052932) (lf 7896071253637961613364) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047258149) (lf 1130534360165761072) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3244397) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 7822284261949826400280) (lf 131404458762415) (lf 131404458762415)) (node (lf 999913480043151502) (lf 698134917183275016) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 1080994218402152620) (lf 140754334613612) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7822122132367603810436) (lf 878288799225069596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 64324987297813) (lf 10469605404) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116066455) (lf 738675560569667598) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1409392645) (lf 3490065) (lf 127556503011396) (lf 1409392645)) (node (lf 999903581552459926) (lf 14228414548) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12684992669) (lf 7896071249239915102252) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 16510050422) (lf 1827031) (lf 1827031))) (node (node (lf 24740957888523) (lf 3293511) (lf 8560262124484747264048) (lf 24740957888523)) (node (lf 26941055082509) (lf 819734302119346192) (lf 26941055082509) (lf 26941055082509)) (node (lf 15637995717) (lf 131953475846196) (lf 15637995717) (lf 15637995717)) (node (lf 9003074085041038983332) (lf 1130534361507938372) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 114908697059469) (lf 3342709) (lf 114908697059469) (lf 114908697059469)) (node (lf 26941189365777) (lf 131951596797976) (lf 26941189365777) (lf 26941189365777)) (node (lf 16175079633) (lf 891797947497889800) (lf 16175079633) (lf 16175079633)) (node (lf 16040911023) (lf 135249057988616) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 864777994370547742) (lf 100615582834835) (lf 100615582834835)) (node (lf 11437260579116744491030) (lf 8264916051025648255006) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123709622509781) (lf 10403086356) (lf 123709622509781) (lf 123709622509781)) (node (lf 7986896951) (lf 8707538824106122330132) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 7231862348606289805445) (lf 3359007) (lf 127557845188696) (lf 7231862348606289805445)) (node (lf 125906229502117) (lf 5756068777307456864272) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819292319) (lf 131952938975276) (lf 12819292319) (lf 12819292319)) (node (lf 141302345474257) (lf 1130500274633703462) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95118293082253) (lf 3424599) (lf 1153051260938453072) (lf 95118293082253)) (node (lf 130304007577765) (lf 8855401004873196158992) (lf 130304007577765) (lf 130304007577765)) (node (lf 1044953874766020804) (lf 8855446061760190873654) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 16040911047) (lf 140750776483867) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (node (lf 7583703057) (lf 7822194192156302082076) (lf 7583703057) (lf 7583703057)) (node (lf 8929188018558074372242) (lf 140747891343368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 132507192107217) (lf 1153051256106614792) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7896026205551489900690) (lf 107213927055404) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076653868811560468630) (lf 7084369466302363254814) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843417) (lf 1107970730417373204) (lf 1843417) (lf 1843417)) (node (lf 17248985321) (lf 96767089967126) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 13355786375) (lf 3457325) (lf 17181884534) (lf 13355786375)) (node (lf 819750800901554310) (lf 7822122127965194256400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 581699) (lf 1080959575597350958) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163))) (node (node (lf 87420906365067) (lf 3440993) (lf 87420906365067) (lf 87420906365067)) (node (lf 61026184060967) (lf 7822194189957278826520) (lf 61026184060967) (lf 61026184060967)) (node (lf 59928551710733) (lf 123158187999296) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 1071975468972752984) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 734173610880778264) (lf 86321931657363) (lf 86321931657363)) (node (lf 1080969475564880016) (lf 8855247889082935050268) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 9002984002601856041108) (lf 1130512367516958732) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 8560027917512914272268) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10268893321) (lf 954862087988478004) (lf 10268893321) (lf 10268893321)) (node (lf 516139) (lf 7896161313535881281566) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 1071941933532561430) (lf 1810587) (lf 1810587)) (node (lf 17248952513) (lf 107763145932836) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1597575) (lf 3178761) (lf 107763951239216) (lf 1597575)) (node (lf 990878240020267148) (lf 116559171977292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1548349) (lf 7822230229749414133804) (lf 1548349) (lf 1548349)) (node (lf 14832803997) (lf 16846028880) (lf 14832803997) (lf 14832803997))) (node (node (lf 1006739467) (lf 3522881) (lf 8560081975002093977638) (lf 1006739467)) (node (lf 3154485291) (lf 8855211853688846254096) (lf 3154485291) (lf 3154485291)) (node (lf 1468229558381068294) (lf 954862082686812212) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 7852564549) (lf 140754334122032) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898505) (lf 3211631) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746023) (lf 963853888912982040) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071978770662473870) (lf 698139315229851656) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 131957302001836) (lf 76974940848136) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 7822230220957885309060) (lf 864780749122306076) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12148170901) (lf 116558702215196) (lf 12148170901) (lf 12148170901)) (node (lf 9076770979996205891734) (lf 882790748645785614) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13724904574675183108148) (lf 6125057700878335901710) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4630683653) (lf 3162391) (lf 17181474884) (lf 4630683653)) (node (lf 319523) (lf 1080981571400237142) (lf 319523) (lf 319523)) (node (lf 4362592287) (lf 954857684640301100) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 747687708499165220) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 42333143965709) (lf 3391821) (lf 8781713125362212110384) (lf 42333143965709)) (node (lf 90671650296583557193433100) (lf 864770298393133072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027382921) (lf 8855301946572114755638) (lf 14027382921) (lf 14027382921)) (node (lf 7047274567) (lf 1130538759554515012) (lf 7047274567) (lf 7047274567))) (node (node (lf 97316510998665) (lf 3309943) (lf 97316510998665) (lf 97316510998665)) (node (lf 7583703087) (lf 7084261378811794538524) (lf 7583703087) (lf 7583703087)) (node (lf 15101206673) (lf 972862740790706184) (lf 15101206673) (lf 15101206673)) (node (lf 62129856946257) (lf 7969732104954111623176) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118208171548823) (lf 963857187447529502) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282388647) (lf 783713201681711134) (lf 12282388647) (lf 12282388647)) (node (lf 15101272279) (lf 792718756500865044) (lf 15101272279) (lf 15101272279)) (node (lf 13798700558169410289718) (lf 107762072190996) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 2617319431) (lf 3490079) (lf 17181638744) (lf 2617319431)) (node (lf 1026915284114751620) (lf 7084234350616960499728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1441187619047702576) (lf 7822239238048180518958) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1153045214564942032) (lf 1130512369261789222) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 774698310208405636) (lf 3211609) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 130304812884133) (lf 131951059927056) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044953874766020744) (lf 963875879145537600) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 15503777959) (lf 1130531063778312272) (lf 15503777959) (lf 15503777959))) (node (node (lf 7748434236364146507923) (lf 878288798419763216) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 6715398554930970476572) (lf 132503030849709) (lf 132503030849709)) (node (lf 64327403610133) (lf 698139315498287116) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507192074417) (lf 90169349013516) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1253401) (lf 1080971124496269356) (lf 1253401) (lf 1253401)) (node (lf 12953510041) (lf 8855256897381701435422) (lf 12953510041) (lf 12953510041)) (node (lf 778333) (lf 747682760361295894) (lf 778333) (lf 778333)) (node (lf 2007257) (lf 129752439291926) (lf 2007257) (lf 2007257)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 1153012775078117412) (lf 11208417415)) (node (lf 8486322024707295297670) (lf 6346391609265000529936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 116559910174766) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 882802294390292528) (lf 1892547) (lf 1892547))) (node (node (lf 96217938927759) (lf 3539297) (lf 96217938927759) (lf 96217938927759)) (node (lf 91276186993368266130636814) (lf 7084333434206809341976) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 14227767372) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130538760896692312) (lf 1941613) (lf 1941613))) (node (node (lf 117108525670547) (lf 878307490654584856) (lf 117108525670547) (lf 117108525670547)) (node (lf 7717953587) (lf 7822239228152575868956) (lf 7717953587) (lf 7717953587)) (node (lf 65426915254355) (lf 1044920335097200652) (lf 65426915254355) (lf 65426915254355)) (node (lf 8892402629997261095088) (lf 1153049057351761932) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 972861642219094152) (lf 864791194952532022) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1564861) (lf 8855401012569777553438) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 1130538756467507222) (lf 1826971) (lf 1826971)) (node (lf 3162371) (lf 127554355527716) (lf 3162371) (lf 3162371)))))))
set_option maxRecDepth 524288 in
private def p34062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489e30f821ea42318042fd8598914b22944a3806d2421489601f855d02aa12340d988a3107f251441f493f916e24fc3df522385e21ca2910c3a3073e107290fc8a50aba251c46f85b4a43b1bc438550ed8de243b290dc31122b5486633f86810055485e3628728a42b1b1424f521380c2127a1e9c06124050f3e1e783d30839250644989409207251c4818670927f23c449f48ab8f32203e40788aa9273251449c48219042022a908c8b123394816902808aa41f0f2413e515783e6455a906c83710b1208641088a4a41700d42d052098da615b2903c24704f94816413889311724672901c4770d8e160c25052018626456a8ffc7870f7d0b6616c82cb083947f689488b0a3f722dc8fd86e49003200445151fb91e224422d0c4750d3e156c246459f8b3e17e42d051f98a9616728fbc55d0919468636385890941029e0258021014e468420e51f5808604cc85a482d927620b28f9c013001e074a420c923108147c629c9176a3df0814313844d0fde43cc11651ed8c6e12942cc51eb8c3618c432d51278106449a8f4c1bf0c7216728f3c1870c3e15d28f2c53723c718cc32f51e1993a477e21084231849076e021809b0032037a0ebc1db0036075a8eec245009a096a8edc43f0c5245b28ecc5d7239114f629e85d70fea198238fc61b0b96196a38dc71f0cea1c6a8ebc65d09a2197a43bc92f10ed475628e8515015a044a43cc8a110f10c1614f830484c71ad413145698ad2182a8e9c6f70e71474605280da847310141ff86350471473e083802aa39b055c0ea51cb8ce619d439c51c98ff219828e0c5fd0a2d440e8818304846f0824072823690eb470443a51c782ae066a8e2c0a50225470e31b860aa16b029406f50b1a16642d439e90b0a38325244a751b382fe46ca8dfc24704ff1b7413f516788a2459a331c5ef0cc546f6319865b0cc717cc28a449788fa186c24b42378c7608da330c6630bde19828ddc61d22ed46e631c8598a36f0eec8dac9511113250c44451b38c3e11a28d8c2e705de0aa406e51af8fea1ce489ac4592269088e1038222a35b114439c51ab8c6a196a8d4c0a501b9469e106820701b915362a68794a34b242c8d1c947126146861cf8194915f0924154802a90032004457849ea33f0074346519d8d96127e23b849ea3370c5c39c486588ee01b425047a18d42094c3d088651267248c4995199848e1b6434651978c66145a8cac6d900ea09ea8c9c07122e920864a38820a3234614462518f915e251440f518d854e0c92468c94311a11e3e34687e90f1e182a8c5c23d00721a5c1294867847a219c1295189887a11828c3c42508c5122e23a848a893711dc24d5185928a22ba8c1d183230a404c1408ffea30b0a3c1448ff2a3073fd4813828520154606038917f80ee145a8beca6514ba06c452c517b8106145a3c6c7e90f1945e623a8695091545de319865a8f1b1e343055175854e02ac08940e582ae065a070c0e1002203928b9c5250259441e22b9106a2db45b43235171840a11140d2822ca2df19248b6c46522d723ec47e889ca2d3082411b5167854e0d6c19551658b1e067e40a885a83330664009819e900b091402386b3074e0982401c00d100a200a8b1c64922c31fc488fd0f111e5211e4a1884680130024000911e904b452c412515f848e09ea2b6c2470ad9457612386df04f515b61e3827c8acf159c2b6860aa2b7091c369827aa2b30e3420e48e180a6066a405c80b11c216c28abc15703b145561238276a2a711f424b515188fa091402a802a9b5b1ab424b491d928a2472407c80f126936ae6d68dab0c15453e47888aaa29b1ddc1bb4863928e218a434c57d0b6105660ac841c9027204c43440af841a02ba187c30f0612107288fc5b1223e12328a5c92311c144ee28485070655206e4308649103623fa42bd13b10ad4526390832aa28f23cc32451458dba09f28a1c24704fd45060ae81d2a27f055c0e950e78c3a439a89ec111065544ee4a688f2a273063c0bf802aa26f05ec0c4802a8443187c11051358c7608240888238a267091c36f827ea26310c4239512f914e20a649d8828a243081c890512d915220f6491883c922f24ec48b512b8c3a2e5a894c9471149449e36f827ca24b245c49d88a691a725344695123906e23d246cc94910e9235e47e88d8902b205446b51218862088a433c8ab11e2219a88fc8a5128e237a876c67121da228a4a5c8a5128e242a494c9290ea124b615383269253252c4a68928902f205c496511d87ae1044197511b8492092c20e5119854e0baa88bc817106a04b2426c897106f25244264819903220da440c9491101445624084830c15444e2a3858ea2230e14887c2a708661072886c435030a11a2885c223043e10d40cd510986f60eea883c209037a08da882d0e908cd227e40d889e920320044808670a2071fc4880c95310fb24bc43e487b929a21ea87fc157005543f61048238a1f7152c2ba50f9840a0d6421f8465045e43de44a90f5929a215a879c95510bf23f442f50f1929a252a877c43305cd43b64a28900a1d71194874c94b129a2252873c4370445439610180bd042a04b4419c84d129220ca110c207030e0882234c2070441119e23483ed08cd438e1018613084a084a326c2050c5210fc116464b8c9a177c32550e18876119a86fc6fd082e182a86ec4eb0a29) (ReplayFast.packedGroup 6 0x6943728abb04de1cec1f091fe900729943ea8fd30b12401a078d19d116244a47fb9225100503b60fe886f00ca08fc03982ef24ba3ddc07680f1013e200e3f18f7881db44a4032823f044e07540eb91cd02a60ebc13780ed10063f347ba803f1eb93f3691280371f994a662388378a343132c7fe4fcf9f123fcc0b9908b23413dde03982ef1eee027c078822703aa47340a98fcf006e20428ffc2f106ed46867fd9299234216947fc926f1fa6467480488b511961f3c3ec900723fe40128d0c07305de49747fc8477233a22c4459882d00ca08fc7af809f01e2089c0ea91cd02a646847dc529f8806088a94cc1f703f64a6294ec6930dc94a6603285a51ff23ee49378fd3233a22d44209163076a401c3e7900890531a443a486e482e73fcc7c484c11ffa01dc7fd929902e60bbc92e8fff00ca3d7c04f9225007613ec45188a7105620a446480f3019614b417882b30e760dc494dc471201116061d4857082e707dc0fd8fff00ca08fc0ef84751ff616040588fd31c063ee401f91f70aba055445188a90ffe20f48a580a302e516067fd8fd31ebe16047dc529989723fda2c0c03f013e13ec94c4173a47205cc2da85b10852184c10a863f0b02223c425521fa43e47da94cc47502aa15743ff88a309114a5e31e87fca52b22949125293a30a4672948c18102bd489601d9224a3ff0ed48ff528f8d3e123293dd27b01e54a363998518a51704847fa508b8d821b2c8455289886211a2943c45304654a1622b8232a50702a406e5281870e057a93fc247005549f612386d9240e00ac1c5815ea4f720b440352798bf6196a400c6bf100149de1899194a4eb232445352738c6a08d2938c9090dc949be7fc8ffd0b0a3f4a723ce451c8e182a88ec455223949b631d8234a4d713ec24546658cca122a92ecf8902363d7a91dc4ed0a35464635f874f093e464429750938e9e1d1c849522589f645e28d0c0371005442e0ab8904a1cb17e43008516a1bf13b4015479fa34a1e7a383c51d0e0d2536066802a929318d487e49458c3a10d411149438c3a087a49ed1770c66498249dc519125f0c4c491c6d922bd241e41e800c920b07540ec845711fb18ec87e4853a2ee18cc42948fb83c64892472c1e311c9029e10680a684ef01fc13b47a1847a1e82478c207221523be21590e491db1fac86f42ef80860bba475c07124b923a63a0923a91cf11dc8d048a18ec6466a109c203042508be102822e84a708f412942158406085210bc203042d083e101820e8423080c108448788ea121a244c4750911123e23a848e84630814118422d840a08b2115c205045509be11f826e894711dc25148619142218242ac8a110a9212645088489073228441c488d91fa2232037c8fd00dd224e47e88fa9023224c408482f912620ba413c893104d15264788548903b23c440e480d91e22032471c8f111c522de47888b6918324bc4604871925e21c241ac92f1069220e4a1888290ff252443f48099292202245fc949117d223e4a6888e910b2534442438392460e0a465c923127913a649d84e8919324ec46447ff928a1ffa338c9070ce122f648286708bdb23bc2f648bb91d617b2447c8e70bd9223647685ec90ff23a42f6454991961522274c8bb09d1207645e84e887fb223c1fe4809911a0ff21c1c87f070501be40e806e801b20240064807900e00323ffc7ff00192036406800c902320440065227840e489a90ac067242949a630e91aaa3d716dc8f54263848a098a8cac247232915363f4854ca33b01b48ce4dad88fa36b22b6c07f0ad9439e10390e682bf082c0af47958fd21e52158c249056109e61238278843b081c10e421f840e087a112c20704490986122826084bb091412e425f848a097a37ec7eb0df90e4612583908aaf120c2ab425b848a096a11ac209046908ee104823a8467082411943d580fe0f52904c07f2411486e03d921aa267020c899526780ce01b47cf427b805619fc13d4277848e075c07f8276a4cb152c2cc5263836a00aa177c13f01350ba6174840305dd49862f9851aa4bf1ccc3bf525d8272026a92dc73d0dc949663e2859ca3ef00fc8fb51118092135a448c5ef10a717cc28b431f88aa444218dc85307fa23f4448427d80ea091c8ca86d906360c7c13e525791ea191292ac075241d21be449886e84fb09f48a2c3bf08392506089836f238a0ddc055876f05d9210e3df894110850f5612383d52289494e40188b0a4a318042d1524f848e0f2436e8278a49b091c13e827b077e0c3a907c247241d492e47a88cf9292233a8fbc4750d2a47da2b7c84d08bd128623b84a08ad315bc2b4448d88ea123213fc07f048e0f5413f52498d7e127a922c2472489491e084802a894316142505127848e0f248935245878e449a921c0a90c15483e36e920ea4831be4305523f8dee1c528b1c15503c606ca4a3c5110c1524c64a389310f31002e00580f2922b189c8b1451d928e245228cc5190bf6147291ec69f0ac21e7a415c9451055248649d8920a4770aec34d84ff2439222e4a6888b07f948e60aa81e30aba00fc0ba523783ce157c2d85231a462022a91ac6a50dee48ce3a987188ccb199424f5231904e224c45c849d88ee12722bdc247224d15de2bb85f10af548be407879e91cb05542ae81b30b62210c44988e4a45b1f142cf522b893e48a6079882d1165)) (q (ReplayFast.packedGroup 6 0xee613383b8a3c714e48f153078c62170c32e53058b8645da981c61b0b9e47c2980c72312514bfe30e87f90bb64bf6319865ca5e7187497952fb8fee11ca97cc10322cd24a649487f0a5ef1fe423952f5917e140a979c7fb23c94bc631a910687fb0dec13383fd10fa0c02968c45925a14bbe22687ef21e608ba976c16904254bae1d6841105cd4ba62f38502a5cf064423452e5a5921fca971c88d12a94b8631885c10cb94b7e1b092dd88a211ca96dc61d25114b663de87eea5af1fe496752d586f6222a965d2cb0a011856213861501924b4e0b88216a59f173496752d181fe2522967c61b0cb94b3607f832aa597230442852c991ae2552963c0d704454b1617292c385561c52960c05104b54afe354825ca57b187489052bb84ba096c339800f22bd4ae630e8222a2e703040758337045e45cc41a885ca56f1aa495ac04704bd43fe03c90fe864301ec190528f8ac24a3a7d1c07b1f454ace018908aa563225423252a180a24a82957c63921f94ab635a805521014aae8af831f240d0eae02886b30756098256bc4a515ad4aa635a805522a54a9e0ab83a503354a961d38260a10f015484349478a1e251a951c8c910454a86354929b874a098294cc6a3091549ae351926aa5274a4c40f5295a5164934339826104be0e74164830f083a0f148aa528b85a60e8412d5275859210728a6c31508d64532937c05b242a499e8c7808a85bb0e8416e48bb91a222ea92ec6b304c1494e2f7859ca45310cc88c51ff8372057a8e1c6a904bd46862a591c2a25f17e432d508b8aba1232844c1f101350b7616e825aa10f1b4c3549081a40e457c130831f04bd401635a82609ff31ad412f4f9f8d2a3e7a7fbc2d504bd3f3e0f18fcd89421614405c80b11693eb60aa809f006e3eb27dcc07303ee026a7d6c47724a612827d5c04704b5241e01f847502aa241c91c4fa980ea026a7d3c63b22d1221e44383ba891300fc2444fa58dbe040c8af432186421b648a14fa38642248a7d0c02b038a044a7bac5550f22057a250c06b0941380e3c385a10f7e232c4544005800a3e2249dc03b09f61992487c64710fe23d2332c52d118e231489491850cc91f5e033921505f248a2320c5f90c02146a07ac15f0055019648586e4800b00140338ffb00ca01d407a92551ffa401c26a84cb03fa1b1c7ff8ff7093e1a5445891852252242491286e51ebe1d3c1778ff48b6717fc30485168a5f47f490a43cf8bba026a0a9c075127503d600280671ff6126403280750b4a054c24284d70da6457c90382f1075e0f3c92a92091c06401c937920301ea22d48a587d70b5d0f3e002849900ca3fec03a893b251503d631f864100ce1b1c9018583116222cc45a9129105a248446580f501e61efc00180a30cde19a43c4844d091621fc291894f242e1fc20a9c1531fee13347ff4153800a019c35f849f230a242435f81530dca1a4c80287d92011054e03280751ff61d3c0a984990a310c2633d871482a724bc7fa4005800a0c247fc40059f423fe47fd80050e9e048403284b9079e054c29788c9121a3fdc34a86e50d7a4954803415389721b7c03a857b22be11541d7847f0e9e048419882470c7a3fdc80481530e660f843fe41538d2a0bc47d190030656010c35d82ad0dca00ac485890902a644a4415883f23ee3ee48858fd300c603cc001848d0b5a3e921e7c06507c615ea002c00500ca01d4184893b21010c262608ffc800b019403a8ffb1eea0454945925d1c0a381c7fc892f05de130c25c86df0af6400c0ef8fff1fee457c1d786bb0e861a5417883090dca242c484890f225224748a591f70e523ee437881f120023f4c16d8063000a16cc2c380e1200e08641e740058a4a1a544858909225220fc8bc8487000a3e962d381b29eeb3fd47ba8fa100ca01d41778ffb00ca01d44978fa39ff212e48018ff71ebe1d0c7bcd22509f6200a7bac06500ea24bc7ba8f790a313e867fc8f7989863ffa7bac06500ea24bc7ba8f7900c63fe425c90031fee3f4c35d869503e23ee47cfd1f71f0f252c3724f799ff6019403a892f1eea025c04c8075048e3fe423f84b90dbe400c7fb915f0d761a5417886e512162424894882b244a47dc0798f5f1f720274015817701b93dd67fd8743200505ce229847280cb01947c440f18f5a15c2032cff31ff6019494580f11eea13542668ff51fee3ff4033919d05ea22cc41680f3000622c489485a102e53dd67ba82891ffd3dd60328ff481971a6c04f803b0576032c897848a81e303c47ba4f7788a623f27bac06523053d76144908e9eb713e48bc4abba2f2200e93a852c80cb200c03244898aba1222401c7e120111f5e2ad8173a00a1f5c80440f189863fe2032cffb02e63f3c0328f9f1f4e3e947d1908b24ce132c7d085dd01e204fc94a8f5a81e31a5445292251eb603c4484918509460bbc0398f870b121f547d540f190521b947d4873b05b64a647d640ed8d2a1b92032cfcf02e63fec8d084d71fe6422c7fc919d230a2424032811524ba3ffc7fb88290d2a400437282db0e764a6c1bc4065a11611dc8ce88b1117222cc41680ed1ffe07f48ce9185121222cc4168065211620a4078813f100603d417882fd15761a54372873b03b60ddc16d8471212d2aee843908905b61d641b94803827e46748c2890903fa22e4437806510063fdc7e98695034e) (q (ReplayFast.packedGroup 6 0x1d741478d4312271b4c353920f0d1a1f743ca48e99232345c15d8405082e0bac206833f065638bc3a086f105e234cc47484ff122624740818a99242e277a48cc417081a0cfc19581030572011c4ee8049080a105c175840d067e0c9c71782070bfe181448c875d1ae20a3c75692552412135475e8de71d5216742c38b59188202fc54e4919882e103419f82b9008e27742fb8609008a1d04378832705e200b420282eb0bfe181448c8d6711d213fc4898a99123a049c3948ffb0d8a44ec72349198e8210142fb84130c0a0a3c48c84ff1afe357c3ee84d51b1215d41d6891b8ac20e5c60f49198d361bc41038b550e16244c48c891b123a453c4098729091e094c35c86c302e2481c1e48dd693bf105c2068d171a6e049c89d8d3a8ebb1d7402a80491a511d7669980471c851a76750850927390cfe19f869d0eba277a6adc62907e1277e6948ee10526457c3698e4a8ebb1a7419f8ee1051a0a3c8af86d31a851a766b182b9080a105c175833f1c5e277402487410d3a390c27f8c0d188a0bdc19e8e3f0eba2a6234ec049051e0a0434e84ff1d5a456c72c469d85021a7402287410de200b41038c0d16aa1c2c622833d12362a6440980930eba094c57a81691b750cfe717820d0416454415c8047005a0cfc68b82871ad2457c36982931afd0cfe19f89d789fe1a6c4e7c8e91232453c245475da2be1b4c29d877e867f34cc1438e5922be1b4c1498eac8573101420b82eb27460ae4202841705d6082c206820d067e27743ae8327048e2794015475d93ba275c105820d139e277c3ae8f1105ee39b413dc24704f51d764e789d70c12082c2ff820d09fa1d746978ee50a2a0bdc23f927f1cc11d76304820b0bfe08343ae82470056351e23f851e9a5f083410485350225277e4e7820b041a08246c18d870e820bdc17c8d691ab6091c089802b08fa277c29d939c93bb27749cf8d8293bb0adc15d8e4c8ebb1d7417c82f51ce11d7630485ff0bee18146cc82f71b550cfe202841705d63a4c3ae8d6c8573101420b82eb05723a4c6b6833f0ebb390415e820b041a275c27e84ff1d0e39fc23e802b048e395426382831a5d0cfe202841705d64e8a15cc405082e0bac6a393ab081a0ae419282b9041608349d482bb139e0cfc9d18eb1275a00ac4ee875d274d4eb630485ff08fe277c3ae8516a747082c10693a2a757351c202841705d60ae428593a7275335a414082891ace470c6bf53a78416083415d89d7273a13f48a88e61274b0a047fd53a384be091433b802aa74310fc23149d7841608344ea89d700554e769ce84fd09f235c29cecd7909fe3a92781ceb1099a3b867708281051a34aa770ce3f050e34a2758ceb1051e0a2471f4eb19c960a047344d47880a105c17582b9041608347368eb1005609146a34eb1880a105c17582b91cda4e746a3c2811c990ae6105820d048e00ac33b82b91b06351c12f8e4c9a8f11f475882b713ae13ec770828f1e060a342698d4685734e8415c89e4a74319dc23e93a10576275c27f825f1c854e8612f8d66939f082c10689cf139a00aa9cfc2b91acd4e7633b825e9017160c4059202a55b1b7c04192aca7370e9c12e5399819208529cbc6ad0d5615c2946c533094a044494646fb8fd61bec30540ad8c3e02b4052860b080e088a9cac61325d94e4e0e381cd00554e4631382030c2621fa9c7c2ad06554e361a4808902614e2e22b8639039e45a29c4c61326e14e1e22b81bd04654e1631c81bf04694e0e31c81bf22d14e0622b81cb04654dfe30993712246191a9bec61326e24dee89186489073192c096883911fd4de630085fb0b390fc611782c790ae191a161c2c707e20b0a9bbd0f121ea11349a8822f0e424dd6073851ea4a318dc928851ea6e7152c31b84a50b7247b42cd87b323df06848f75371885602f410a53478e3a1dfa848c0b101ce053283ec5c123e13d0e31885c10cb515962a385a90ac917ae226934689df3d0c848828b20f90cb62f584ef0ac50ca6196840b06514dbe31b81b90b9216729b6c187244d4d3621a934ca6d7040c399836506554da60c38572a6cf187488653658bb6150a9b1c6310cb94d8636e8278a6bf154c0af535d90f621ca9adc07b22a94d6619c829f0e0603241625357853e099c18053558af614629a9c72326a3113431787f0a69f13b4057534d830a08729a5c6af04bd4d2630e91f0a68f43cc118514981ce45229a2c88b10e60b028f1c61d23c54d0e03f9154a6831abc12e533f84ce0bfa99ec5db0cc14cee228836308e54ce614f83390589479630e91e4873714ec0a742b587f60ad41cd53378a761ccc081851aa64b13b49925335901a22f2388c7130e221a32999c4410fdd47963fa91e4a663176c997c7f50a6e198297ac61b0b9a47c22c7d2c90b1d24ae49487510bce4bd44955311886e035c10e817703064b1c2f9808d005622bc9888139015d4c9e06a9326a65b0d54230532b820624f2994c7230fe14c9e067802aa64b03e40575323877646d68da87ee8a871fd42a153218c3a439c234804b01a205dc015531f9112216a98ec6d904f14c6e31993198a6e196a98ac43726294c5e2a7815ea13f0a0c84f45438a86198298ac61d258d4c4606b821d26220baa989c2eb261e0b92988c2e503064c3e3578260a5bb10bc1ad92dca61b152c2cd530b8a760542984c4af0d19) (ReplayFast.packedGroup 6 0x1a8c2424d618d3a0ae46b08ad71afd35867068d330d3a3e8c47482470c12082c2ff820d1ac2011c6b3c02b08fe145a6b0c28f1acd1a766c788e91a66091c706820b041a1a7476e8d9908fe00ac02389df851e3fea34ec8e91a66091c304820b0bfe083434e80471ac11a7670688e91a66363c4ef82471bee105c202840d05ca36648ae832b1bd635d4081869c9aeb3ab41478e429ac300ac55dc47f0a29277e1598d2f1af2091c6fb8d61041608344ef8d7508fe00ac0168deb024e0adc27d8e4b21262aea6f5cd67051e35fa6c7c60911d217fc26185149af335e415b8ffa9ac335846b84d3391d238346998d8f1b32130c7584d8f9bd6363c7264d758c1217fc2fb86051aea0adc7234e4d8a2638626fbc20b041a11f4024802a9bd7383420b84051a660b9415c86090bfe3ac491a851a9b1f12646998e0d1b323ac415c86f7080a105c69982e50d4a48ca6b4c6870e39358615b8e429a6738744748e0d1ac608341058245008e00ac8a88e130bee181427d8e090512389c26a92a10ae6388c6db855d144534be02393a293bf12646cc48e9857238347288d2f13be34cc35288e91b31352e75a8d9f1f46396269dd2091bed34ce6a1820b041a0a347278e4a93bf394471382b913be2b5e35288e894cb091c73049df85720834105847f1a96091c015802d093234bc70684170bfe103430284b7248a45742bd87e5241e0cac2ce8fa513be393456b8ed91bd63bac2c381e507c6299256bcd331d6a3aa475e8de70e8e161c56b87671d8134ce2ff86050b3a34ec6be8ef709f634ca69dcd3b1b1a3c646fe84fb0e8e01740f2852d2546022a69dcd3b09f6361c6b087470b0e2b5c3b38d8e9a772b2c2c38df71a671d1c3778ace93bf17fc302859d1a2e34ec6998d2313be34fc6a984fb0b0e2b2a6a5cd691a5634bc69d8d171a6e1b4415c847f1c1a105c105840d0bee18141068ee1048a454495087e51a66347c2b98d3f09f6157473083271a960bdc6394e618d4a104c30286f70d1a1f743e987949ad334dc6978e0d041617dc302820d1c9a0a1c7708d691cc2454495087e51cb215cc6dd8e6509f615740a88ac89ce31d4c38a4d379ca238346a182871cd134be7288e271ce2383420b84051cea0b947728d171e2212f469b8d4b0d8a083410591511a6600ec20b840d099e1f5c69f8d1b1a5e0c9c90383af229e1f4c6a9514f8b06380c3ee8d4e9e23352c106820b22a2105c20686d30da21b3c4768d2b064e014417b87e51a3e354c69b8d330bfe17dc3028d3f0b3215cc2ae858318f53b967888e71097a3b92788c20d0416101420b8e7505ca45447388e13006a3c4445891290fba1f949508e871c653c4671785091c321b149094f078aba202a772c6090bfe147a749ce931d4a2a5c19c8ac49d4b0cd41a18a9e9d272a44555834f15493a1e947920b1b9139d615c87690e3539c615c86f70eae39c473a86a50e2d39fe019802f1acd39d67288e2692d7027c915496992d6169c4b44e7185721bdc3ab8405082e0b94736c6af0e29394670682931a49393e8a884da9c9b04a40918d789b3318242ff85148faf027c08c87d6894701842514d838dee4662620c2851c81307e29a8150981b11f423f84dc95f30f1c0ee92450b3127762d2820b0bee18141068e7f13ae36fc2b9855d03c6261c4c2802a93af082c10385f70c0a065c2c0c5810329246e030805f00ba3a0c72a92451bc5244e148929b1c8123b6105820d243123a63a9923e90cf19ec38e42b985723832242c48511d21f6e433848a8d3b049c27d8a9885730ae4715433f87ba481a15cc2b9080a105c175833f0d3a1f6c15d88ed00920254489875d12363a949ce81271531246e269828f1d59244e15d84ff15320cf41ab8c0d0e663112476c2b90d3a101420b82eb0fb623b448d84ff1225246e3ae8d33098a0a3c6a1491385720cfc34e8405082e0bac3ed88ed0576142c68d8119028e2a62476c2bb080a105c1758d3b09fa049c48947db9a2e0124023804513ba359c1478d7f11da134c9ce87db1abe35c42fb86051afa15cc2ae8c3e91db357c6b38d71080a17dc20986051b120eb42bc891a8d3b358c19f82b90d3a23b44eb82930a1636924ebc29313ae3ab402a8a9d851a392a4ebc1230195246627f848a91db1a7409182bb010e101420b82eb11da244e0a88a9891db13f41498edc8d3b0a3434e48e9840e2d542fb860502e205a461f8af50ba615ca34ec69d010e3b8415d82b9080a105c175820b0bee1814106915100a21aa49cd8579050e39646dd8e7509fe158461f469d867e1b3415d8405082e0bac903869d07ba4afa065c4ff01951a763669207080a105c17585ff0c0a48249078ddd1ca21f94724859d0b0e07941f18af8867f0ae400a8017080a105c17586090bfe10342fb84130c0a23b419f832711d20a3414989190d3a393c4898f069233104c3028d671afe244e35486d3241e2a7234ec5f70c120ae42ff860511da105c206833f064e23a4146829312260cac0168015002e101417581231232275c27f869c93af0aec0818a98923324644eb8eac92330aec36984130c0a482490789190d522a76346939b0f2924662ff84990c0a168c7218ddd1ca213fc2c48c409227005400b84130c0a01544898e4a91d3105c206833f064e17dc2ff86090c0a23b415c8015002e104c48c88e9090a)))) (q (q (ReplayFast.packedGroup 6 0xf4e2ff86050b3a00b43ae8d3f1a3e345c6918d1b1aa611d491c855d02aa027c0318587107628c43ff405d80ba275a09ecd3700f604f202ec2b711da1a741e9800f00f6298c02e8115022e1f6c6bf405d899e0adc476896b13ba1a7477883d301063b242c28e4b0066079402e923087a7133c15b88ed12d6277434e8e4b00663bc40f2805d241e3c3447283d3103e022a1e9c58703ca01748c2882b107e0f4c7648d790af60bc418883af14c6002e00581b291cb0adc476869d040e04544728a63022e35fc57cc2db01c125ae10585ff0c0a082403f83d515f104f609e88e48d3b0a4470244cf899e0adc34e87e512d51a7672c82d7009a1a724b5c6090bfe23b469b8e750bfe18248bd88ec8fb7081c10687da91db25ac4768d42899f14d42674ad7901e48f2531cda50522365a4eecdf3052237724ebc2b71a49133e15b8d250ee2133c35782d704ba0f941bc44cf899e38141488e2692d725ac73482831c9525ae14582911c7d23b669582851a51239610682090622044a3edc2db01b5101635782e104bd0ade15b84050fb6091c6fb81f703fa07ec105820d012e23b4015920708fe0ebc6ed8e191b6e01ac7098e230b0a23923edc96b09861f6a4b5c7db056e1f4c0fb81fd03f6077c2668ddb1c1238647118db71c2638dc0348f06880b01c403a8077080a1f6e6a589d70d563812202c5ff0c1225aa15bc6090bfe0adc3ed840500e201d403b80731bbe378c14489dc880b1f6c15b820b04120ae402188ed14c62b5c6ed81d503a60f2c2024ad7988215b46ee8de3051e37ca531c2e11a5d27766f9896b94ca147a3edc6ab056e082c1048ddb00e607540e983cb078e381420289d68d57011c72c44058bfe181426184d50b310ade15b802d0092011c0218045080a1a0c33a86ab0566358c7028e130d462c9470e84fb0fb636dc2fb860507260e5c71987b10fbe15ca355c2b700861a72202c2b70086101434ecad70e35101615b800f00860ae40228047009217fc2fb869d1ace10141b4847125ba475c8af8e050d5613544eb4405801e010c15c8045008e012456b837705e2358c20286ab098213542688e191c4e398470e806b0d7e365408d896a8d5736dc70985f70c0a15cc4ee8e23097e15740f18e1d14c62ca42948b26880b36dc7098e0515ae10142fb84130c0a1c5435583ad0af238cc1cb85610bae2c240f18e229acf0adc0218ad70ce61c52592c4d1097e27762ff86050342166c2fb85731c322c94711469d812a0ade15b89dd05de359c56b87150416083434e4d678416083434286870055277603b82b711d636742d949d79c120a1471342b79b3a39147218db91b3a06842ff860501360adc0998d671882130c26a859b13ae36ec002828113ba3a2a6b3c609041617fc10682471acd390e6dc8d9d1c8a37dc1238e429c8b18242ff918098833ac46204e43899a3c0c620ce8f188239526dccd9d0c1217fc3578e5904be0b848c082b89b3b36740a08145011e0ae2592cdb7164a384a6cec4c7034217fc2fb86050136134426984bf00b201c403a859b13ae15cc6dd8db90d5e396412f82e11b3a3ab46e68ec9164a3bc26cec23f0d820a246ce8d6d1d163a0c7d68dbe9b7318142fb85730bfe06842cd8db91c8639145928e49050a3bc2722cec9050a3912721ce43050a3ab26dccdcd050a36e272cc2d7269536ee30285f70ae617fc0d0859b1cca397472c8dbb164b16142ae81e316493a8635992a49cf7082c1068247010600aa73ac92f0a35398630485ff041a082408983190a29394607385169c9f174426f4d37862201ec4978d369c9b4a9413083a50ae9363e317822e9a6f18242ff8e4e95af18242ff8d3715ae363c3b88e4d0622393e6bc85149c9b363c56b876b1c9a04e4723494b8dca252c9124e4d95ae363c3b5820d041238347138e091a4a01c4089835f1a5e0a147024e479a4a3836713828b1c11363e56b8d371b1d37ae74e82871cf5366687b84629b1f0ae403e86090bfe14cc28a4ad78a662b5a6bcc08322b935d644b845e9ac321dc44d4ad795ae34de69b87530eae1d6415c86090bfe3584692917b1a65358630485ff22fd352e7068e270512382269bc7590ea60ae403d80711a6d34ce6998e55052639a2699c28705163a3a56bc6090bfe146a532c01d003e1b3473049df8db22992474c2b91c1a358c08c81231b2a01c4692469d8cee121633c802a8573121470682b9048a091c75842b991d20ae434e8d751c190ae634e88e91c1a082c106802b051e0a2415c809b0cee2b5a15cc69d1c1a0834105802b051219dc47682b70572105c20289df05ca098419f8e0895af23b47028e0904c20f6c90349df8d0a19dc2a087188d3b389c242c2b709a623a215bc2b90d3a0adc2428ad71db912164748d330d3a1b6415c9207090a1abc02383dd04c1121615b89df1c190ade6bc82b71a661a7436c915f05e238346b081270e4223a41238df704ca12147508d4b0d7e019c4b54485841a082c6998247090a00ac706869d1f46358409384fb029a259a242ce0d056e1d3c15c8d3311d2091c6fb869d15ae35840938f79090935e670682b71a6623a4123820b041a11fc0158d75808e0a3c7024485808e35d215bc2b91a6623a41238df70d3a2b5c7d18e0d1ac2105c1058405041a3ab427d803b0b6611fc0158047008a0b947258dcd056e) (ReplayFast.packedGroup 6 0x704752c4ad0b3d3a76879822c9d1f20dc1a68d749d17092c7014e8784e624b2741d3512292363a73fc1bf11c937063f582ab083920663178dc087630ec4180412f903204ba73dc1bb24c539d688b885c9cd306d498b4e65821a473a730c1b10c5a117c87b822c9c8b221443d82671c8939762de854b23cd3956224822e9ca7043c9234e4b84160e1c8874e09821638226c3c0eb0892361a724c87710a139161dc83fb05fd390e12a91a89c830bb43b782e49c7f10cc389825705d91826310860a841b083430485150a3612a40894e33a24a1c2a713c17d031a00aa0dec1bd11c9386644b84669c2743dc1174e0da72645a2398c5c50e612cb659681b115dd3826082802a9a8f12046a34cd1962233440d38bdc9c0b0e243ca4ad795ae2a7237ec4eb0df9380e1c3802a9bfb1bbc3bd4819903222726fcc6010a2937de02683ac9bbf0c9c6ef832a9be7412c7fd8285201d37be7c58f89050a3e526f5c04f09c137762348ddd0445379e02691c29bc701f426e4ddf80f6481a6eec04b01bd376e1118469009642d26ebc84d08cd374e0928f629b9b0e2420e4dc988fa11fc26b4dc181d608ba3d7c4910f5e1ada6a7cd4f075936fe20e911b05561a3255dc481157536ee12b82e89b7336648b84db7a1ee117a6d9c433073a49d26d7c04f22a536ae01081d89b4b3cb48058da380ea45526cfc375205d36762e985769b2f0e7420e4d9583220892489c61f1225364e44f84629b1b174c9b44d8989221ada6c3c62d045d35fe21f822e9afb20dc1e54d7186ee40ba6b6c4570839359e0268ff694c710d45314d5f8362355e316822c9aa726fc12f804709c1353e20882ec8e571cac397868c9a8710d42344d3f8a661e0a69dc6370a3534de219835f04ae0a9c1734d3381824e32398c4a50b3d1cb639687310d1934be22491729a5720f498845e382424642056c20701590cb62f1832c856b109c15a4d2988964ca2454c61f11511da62298768882f189420b424d8d760932691c3411d49347e2a9936e819704640654d1b8c5e4bba68bc42925d931060418fa4965300e49354b25807e422a2a4c47b0a910e0e121838289d311e4274481d88f22072494c42b125123be31788ee91db111c4764b0980824a6257cc6b327352a7601f928e94cb10dc9634a638c3e4b9a518c6a904c10b7602682dc91cf01ac47349df88a625224eec7410d8a0be4378872893b710c411048e58c7623924ebc47f1cf526fe02a8ff884c70154131496b889a43d4878896a934b114c9c1496b8c5e23bc11687b303421672499c6110a461922494c6192731246e30c8463109a4e62489c4690446029489c4907831e0892477c44d0fdd23b631592d891d3108c1a6845e879718641e548e588b2044411d48ad8c4e191a454c1910f5a15d2434c437264120f606b934c904f069432648258c4a184c32341cf839e4a122f4d16504590ec687887f10fda17a41d8888a904718b40d3822c904304040a447db86a223ba3b4c36708e51d763148649122a23cc39090f522ce039c117469d8c7617fe08090fc899f191c25ed11f0fdd105e2d39112882711043918343125110368b58648880b149c09643d380f646fa1e5c0bf04290cfe0be88ae856f1abc16f825e849b1a4492d422980e6055c0f881d880bb082c106805c827b1da438a4061803e467a02ec245009a00aa017ce2b00ba04f44eb8d3300c2077415c8083027a275c03081dd057234cc03d802e80c3018474782911c8101861498a9c805f275c30485ff0a3e1bdc09e84130c0a34cc36c856d04520a4c1468ec91b4a37cc7258061023a1abc0ee82b91afe007c007802f013e466413083a5074e37343ca81e1249e0bc4079882d1046022a114c13d1bc63a0c747891b05221afc720849f0d5e077445c82b911d235b4413800f005e022c48981e11b7d08061ee83e703ad04f6374813d03ba0ae400786a504c20adc69287e114ca0f746f58417081a01ec195827883bb0134202413d840204f43f08e52827b0a343f08e9c80bb38ac02e8201027a077470282831c11077616b876b0e3504f630485ff027a0f4c3e981dd049a0f4c76782b7099e08a477b8609027a17dc2ff86051b56080419f8e7f0796079469d43d3925e007c4ef43cb80b6361c78c811724ce480a19fc6a50da6396416b800f067e0972126c5ff0e4204f430481dd027a0932114c207041a0b6c114814309b2013c071424d8c1217fc390851e8453081c57c4201856e1f846ab41dd897a146a02ece2b099e0adc105820900ba09343578e5905ae01449cd800f005a09741c982011c1a1d746a18d3f1a3e353c34a908b0aba22a441e914b126648e491e8d230f0e354c1e581d303ba077c43442019c56017435782d704ba0e4c9cd84cf1cb201540288577005a003c026824d06620adc2ff860512d604f4907859d07a61a741008da31b2636bc6cf822924151a766f98de71b6637bc6fe8df90d2a4acc2ae8787245d080602d82011d5235f46e48efb022e07844108e86840308042c38f0d1d7a375c34a92b3045344b491c42018402081c104869d0482090c4ed89a5137e10ac11493448d3b1f6c6eb869d1b191f6e02d857704121f6c6e68dd31b82357c35e920b0ab6380c23a809f115a2fdc0d588108fb71a746c48d7124161e1c56b469d83ca016c08b809f120e3ae491b88250115)) (q (ReplayFast.packedGroup 6 0x1fa41c7841ca807008400980dca803008406e53ffa1ea43c474153fd8222459a78cc4291e3110161a284048fe718ac3f94ecf884a3b3a9fdc4a509bd4fe63c2850b0ef924c6498890a973705b45cd53f7a566345a9fac6730e714fce0d491b6a7e316ec8fc53efa7d222529f6c1a703d5318687a90f11b1e4d440738c60a1f3110431790f908ca039c44a90f521e208b4477935103421ecc390911c98c31c8419746d18da21a321cac44b088e318215fc395057d4eae9d5884ea36f111c3de91b711d920460b1816f10210c1e3578306a7d7013451853e9a1ea363a183c04704c10c0e18383f706054f9e214861702e2084a741c44d1d05357e2228d5ea7cb152c8f4500580aa4012441c84f11060e629f1c88310b54f86009801b01354f7e3d4868ca4bb013492e539b8046005406e47a3a73622523cec7a30cd21e729eec423058144969ea912501bd4f6e252851ea7b3108c16253d78df2147a577c08915dd4f5600c800f01bd3696317844d0459363e2268d8e854b369489a82a4a7a3177427042a587ba0f9467b83e7166a301421f82a518aa0d342118cd927a2117a9e9c46327a343dc1c053cf8e3641b29e6c08916654f2e2528fa58c6e3e925fec1a9034a2ff29e4c72101ce0ca29aad355065137de0258df6a78f364c3f853c58492091c19353c389d6468298fd31f076d1c5e35787169dd7177477547f38f7a1fca9e0c7350e6e1a3214ed0f1053a4efe3909350853b111410290f521e2363c1d980e711160a7419541cb8396071401553bd81624d3a1d9c4470c5e23bc1d9822c9b9b1fa46e65233a4660caa6d2c3dd1b494eee7998f2b050a3ca29dccf611eda0a2c78f52c781122c0a6d2c3e5022a0a9496383e706de4ed46d253b781122c6a9dac089166936967608da4a76702245884d6d9ada14629d8c5530c151c3631d91150e194ebe2118464a75b216c9d5c84703d54c2628d851909d64c229d1c7ad0c3e4e8a9d4c71b20514e9e3d985a28e1f18ec3874d6d810207621c2c3851ad948e631685a924714e8e0c89368a73f216c42381e8a73b1104232539ba1e223ba9ccce4905890ec6225887b07614dd604481eea6df0a7c15f53698b7643ea994c4f916114c8622990fc91fb114c47e47a78f561e9c39553118c76441a47ec0e711f94bbe2998eeaa5db1dc486e52e78c0617d42b952d9853e21dc15f52c7867a0d2460944e3917e20d4281812d09c64dd2959c84d08c517a631685e89257149c1a2844b0e4624aa952c83302614a3e30b928ea13f471400791a8a10b0d4c1ab8cf49e9f06ec9364f3d9e7a421484f8f4e9e7b3cf4145829120f14a8e48b890ca533185c212928f82d6084a919c737240e0c927a3c433073a48ca79ecf3d050a3d1a942d1532552013c1724fad886609547d6514f886609548a7527f802e00a40cb52758db21ce2938c0bf042149ae2fd926781a202ba931ce6524d9496e2538518a48f15443e087a71c0948fe388923d8dfa1a3291cc5470bd13a76226862f1d3a4d4291bc5f51a8548d62e4859e9ea311347a85233859e1072917c1a91fc548ae8b4807921f94866219818d01b2087290bc09b2416011410e5213a1e223b2815d00b1f1a0bf4815520b8086026a8f3ce650465473e2f785f30a3d467e03981d29e9b129431b85149e8b3d147a64df98c6e37e28c8c08904ce3caa8c0c94f11d945fe038809b0022044a8bdc5570c1545ce316844d11da06c474e51658b923e52772c63b22d23b9487e515d80e60762152c2a507ca33da8a7c04305c945263d987f29ef311247bc513d80fe24ba896c41d00f245d27a8c2a7064a24b407387211ea2363a892c01303b1445e1398326a22701d490350f3a1e634a27bcc72310323d468799350854b0a947bc845d07ce34541ac811506ee2cd404483dd1d821ff47a84f7987ce2cd41528d1506b2119c44c8847113620d444a90f121ea02247bc843307ba336421d88ed07023444602811111ca18ec0d081e903da05842d28d050a4e04c405884a5044a17c42f991ed0a3e1ecc39087eca21f22144224f519ea2368c85150938c5634a2152c3e7054a0d4c1ee8b3501120d7c08a8cd91dee301479681a51fae422e8f98fb89def0d7c1538ef69a6f1c4c69b4ef788b23bda7d6c0d905c936562d49112854b0f9c59a8089190e10f41a0811508ce225444d90f521e221ec442887110320f7464382a519b128f60d091689387187c6ca43b9a63a3d521c0c62f22e10a9639d88ed04ce0a6414a823d0d2e0a941c089c31f5a28f21c0d08b0fda0ee439383811ff1422e3db87bb1ff3240493842a5854a1c941804ff7a49e4c74899915526b601fc9284fad8c721bbc2e28533094a137c26b8049013601cc0868fa5a1ca166a7cad3612266455403f859e9eab44cc9ad85189e8b3d141428f549ef30d4c7bc4f898876118a7bcc441174e109422f8897106e3c661e58d049e23368c79c4f0d85fe3c1e1fd83b69d833b0466c4f0388220eb277dc87710b93bde399913c8e1f10241c3870d9cca43f2333c70f0cce1c32778c6ef0f093bae37784de9dcb06d47324ee1855e1bf248fc91f0e1314743844df99bf2166a76ec50b20a93b6625284d89d9f15bc1e54ec9884a0f2a760c267190d3af62f8859a9d73013c2b94eb580e201e40ff4d939b26255a758c4a50a313ab62bd859e9d53) (q (ReplayFast.packedGroup 6 0x117c52f816b1581296652c85ad1515295e53b85ad14ad133e31384ce8e1f00bc299877508fe01f4a1b87f70fb21f8c270870f02120c541af830b137e50b44a0ce291c0e0a44693470f886a4aa48a989410cf2041c713870f075950dea368435031a374e027821c8aaf50dc6e9402fa8ca144428785330c7a1bbc3bf86ff005e155ca35946d8fc61382a35c5330dde36b43bf4557894a14cc3f180130dde1384356862122f6101c21985570c1545ee009862122f6015402994698fb20eb28bdc415071245eaa32c7e328ca14cc377877f1b5a1382055c435040e01f423f821d04460e7c2fa841d223602ac7135467a2ea509aa32c7e3031a10d429986ef0efe1384341821ca8c711346ad4a6b94fe29ac4948a88a8c302fc59c52b58c52206c1155291975e24a459f4387870e4a426b4c6791ad147fe35792b49d730e1c8ff48678ce6219a0c9c0e303263ae2a2fc1d702bd517621f8464a8b7184c3088b96a8b329fc1a3941ca8af184456854559be604949dd54539fea409c1488f2ca8a3004400781129b7f10cc6df544f8c26183c5cf544d9982357c6794485890a454aa25c8371251512682b8f3105164042a23c33b1e794bae21992ea9b5f415c35f90408d071ab46d745578e3a1a0c2ab5445a04a40441408ffca887047408c8f1ea88310942118b5ca87b50f4a1f8f69022e3cbaa1fc11b023e3c7a42bc857045950f67c88f59024a3c82163c629058e08b2a1dc0c1017a2d02a1cc43f1c25365e1d08d96a11f2504219836e9ea73f0c82d8ad720693d264df8cf509c13cfe7a98f3f050a0a447a44f3f9e7e0a2c83d4f53a11e3d4c14190a89a9f10cc02780531a9d50dea1b8f6902463cbaa1bc12702523c7a6e9d0231ba63cb28d8d1b105d20b9c0258f02a86b06fc2e3859aa867135c356871ca8632a9c19a8a98a5bf18445fa50eba5be43aaa17c61119c950b621a82071c07446c701841ca8570be417a9016a853224c32450eba1d6302c1a48aa4a5bf0d4c96f54279b9a48fa540ca8106a6509a540ca8106762a1aa13c33d17795096314843f2843192442b822ea83b2ebc1a48a86a7c7217c11753df9b3208ba9e6c4491ab54f1e308860f19fd4d762f8815e97570cec1a38baa87e318a421f83f0a68b180428f53399126192a96fc33b068e2a428aec423154104be09784668b1718942c54dab803236aa875c33d06662a5a741d0f121ea0a9c1ae84551d05335e30f8a64990b04049c24c538036003c0ce4c0382024e1a118c62d036208c25eec7a527bd2f0e494884d275d21d699c88751a512ede21e862f069e108456dd0eb1a510ff622b869c872b32d49e3843100b20e549a28adc872b0f8456d93c7086245742ff92df072a0ff45db834b17850ff6643820519b20ff462a4bc3976e2f0c5ee8bf1049e109c9ab829f0e064d721fec4470696109c1fe4adba78e10c402c8adb0bfe300c96f8205089a32141f08cd706f6314c9a2c0d706ce0874898840b05ca4c3e1758051261d314ea108c53084e0ccc14f940b26894f1e9e38cb4a6af0d2c3919356a78f2e9c1f483e122ba17fc66c8b3525a630129aed35d05814ede139873706514ed61278c54a5a70dec0b492d3258e0a0ca0e488382e2220c9f352d386f610a40b4838127c60e62963c44d034a4b1a2ffc63b08a617fa963d31f0701457602c8adca1f30deca084cd1a3ba4b0410e4b2d965a33425fec61f04452ccea048b330d192cb65fe8b2ca10b187c2b94f8d81b23c660c1821c9c333d8c79681171f1938369f0915c99eb011c04d4ba58042006c0894b3380c200940894aef8a26142c26b46b18d621ec23c8c791072128f6214861725a5241e1018205168d21b62f891ec90d743ac47646c98c7628f21e1c1b1236d0f0631c8e0c80b30a9465a92c700b250948428cf708821084232889521ea43c41f18cd9180a4f1c317822d11de363c9a885c905b306843d980e70e424de49ed4059a58e4214a0682a5022a0b6421b902f06ee0bc49da8f39242e01642548075208e4074365919d117221bc1f583af04dd0efe30f843701b2241a16cc115258e38ec842940d054a38f48178377054e0faca13845516660efc16c8f73174e3c6405f88371c3233821dfc2a507d60ebc178811507820efc1e18fe5203a41dc03486c904de21ac4369129116e2bbc79c8ba50a4e239c82a84bf208d2bbe9db8aef084243e25d2c8e7208e01dc25c84c3013640fc833802d22f12cce08a9085205e0ddc15283eb08aa33d459993cd174a300c23381691e7222547e58c61008a3ea2a13d2c7284b0454842902f226a0dda9d9c0bf254a0f2a963c3e9281a4b7468a83e1258e509479c52c7a58e4ecc391826720e24c7480e54259b463b0480e542388a63e9a3f9c4470fe520662258818973705a45cd5421849e314aa0fc24f20115076223862f034a4e7e9cf822c87fb1c8c14f83fca8370bf485154198c6e25aa610c42108463082a0bd135180950562588084a8271f042a88598a3431f043e187109e9f187c8d042f385e60eda3c7ce651e9e00aa36dc6db0f1d504614f84271011503e2188172a7b718dc9ed540d8e3641b4a05cd0518aa1c0c68a54098046007408952d588864b52a03c04b03291e4e3c9855307214f4e22693d28efb1ccc3be53c7980a357c68852618bde49823cac441278d15562aa8794a80b) (ReplayFast.packedGroup 6 0x246c3d7856907120eb42a684030dfa1a3450889ff22e626d2053c02f0a7645843b183651eaa1fdc1f387e30f9e1f643ba92610c8208dc0a48df708b6296405393fb0e1d029e2ba81930746029a6fbc53b0c761a7428d840907fe13b46fb80e2a47b2e442d38b8ea45b111c62d4d4f884a353a8b0c02f0a76053c08183dd26b61f8407c815122c2460a8bec20b2809352e8c18d4b284e0b346cb8d27052638a28b0c04d01c5437e080814ea0a30dac1cd4f538c4e458432340218042038a0cbc6770d0a1c72010c021032d3d2630989ac9e7f10ac10a4f2f8a26137a790c1c32459388e985802e890b303424284e09c3310ac61e4d4fa56608520bcc1791a9d381607593cc805f1f8c0174761887e208a1eac43f230d06460758e54830311fc69d84b121bd00be1f3818107aa06441b4835f005e1d8c3bc9261046e1d8428c8d790c821dd421987d907ba1f3c22d8e051c321d8c3bc851908fe1dd425384a509c21c3c2489459062938667118db31e7d1d8621982070446350c165839f07ba116c20e42378bfa181c28d4191832200bc70c41918fee06443b0818107aa10cc3aa830b0e661f8423f84a909c21f641ee87cf046e35e422d91831a96095c1ce872b1b9a155445741918fc211fc1ea802f0a66129c27086410321381e3b98e069c3314cc26f8e078eb614626a3c6370b3517e62fc934490af215c3244a618dbe1a324adcced0b4e33ca3d3cc010b4e2fea3cfc629109620dc87a88f5045e0484324438984960e223b3ce1928863c840918f58871310441c4923c87ab1fdc1ee87e114c214cc3b3855903021fdc3f087cf07ba1f6401783930a320f542bd876f14b21e7c1ee857b14c60f9c252820101c250f49dc895b09fa3f7c3d38f348ecf14cc3fb87e107ba1d9c530c7330ec64c74530476783021fdc1f387e107ba00bc1ea83310ecd29661c98f3f20b641741d289bf0f0e3d4a3b3c5190af612942548f491e7e3cbc48d8467112a43d43b38a590c9a4eec3d3c1e522f91d9e9dd811f1bdd0f5628c857b26aa298219fc3d50b3106063f181810ece1d843ad92ef09c212a4606876308661d5418587a70f9e0cfc24890510e550cfe11b84332552381c173833f25d506063f1802f03021d9a35bc7ab04ae1ada18ac68d055648fa0c0c63b1a8e10cc299925b0dde4bbc28d84e1094a12a430084ed03024aa40c8876f0fb20f7411b8e8b075a455c11a419183221dfa0c0c7ad030250220c8c71308661f643e78e050e2209141258249062a0eb49428191273551669cd8314a8ab189c8b75453884a45baa04c6010be615d20c0c18b030224149364767805e50243aa863b0eda146c27587670fc61c7435684e0a86f44d41b75431a852255225ec4bd0c9150b62768516a81318ec0179321226a0dbc017863b264244d4a16875b0ec20f743f1931d281150b63f085330efd502687584e1137e3cf28d8c64b235345ac23351518042004c06f505187121532827c4ff1ed10c2e1229150805f00bc289830a9c8710cc1738e4305d5381e21991b09597177426f4a61a1d6509a4e1c441122925962fe86070a2925863098a7c92b729842d58aca8a9f10d44e14315848a0924720402f8fee14cc18a83dd1c0e00bc3f087e30a9e0d7c22d935b281210cc3e792ef09c23034a0e84911c8e01f4a33454f86de0c4453180e1021e0f9c2a78f49277251544b089650192256a703c7e1005e0c54531877f1c0e10cc3f187e10f9e1eb497784e1181a124c03e84a7235245d47208245073a15343884e078fc21dfc3f1802f062a35a4703854fa5de13846068493094a394c10083878a9e0e1a18ac3e70a660f74088935b005e298c3fb87e30fc21f3c3d6810d020e18ec55d942d062a0dba3cfd04d209e412c82990510d3209343c3879e862b10cc270941d09263a2c8d483151c820eb40c088aea85b4d6ca16877f09c250742498e8b0a9a1c441229182a85b43ac7a49452a84f3cb4813828b2015507625386e0870b08241c2534b8e1e3cfa8e8ce2708d146d6058917b884a08528a8c24905cd423ea0e835328b14046357871c9e5f412c807828b1e5d297e52f85ad15813ae685a821c9c0f5144875934b28a5353e2a98eb896a7353c5a983411699353e1a6833716c12c66a188abe962f4094808828920ad295e3078cec877b111c8da83bc9237246c58b85ab19cd246e2d685a716311c3e3878b2b0b56342a387c5ad0b4e2cc22a2c6270c8e23cc87a8d8f151d00be017830b8fc64bba11bc0551a9d0836308860f1445056e215891a805f1f8c017830b1c0e1c3c3ba84a700fa1444287847f0a6618f4270835f08661fdc29983e707ba1f3c3ec815b2812423c8ba820d08b6095ca13415b886608240838e8b062a0eb411b819702b6103c3044315848a095c16491510aaa48fa185c7e308fe01f4703802f0fee0dbc084870f02220c44185831523a21dd419885110a1e14cc07384e128924ee44df8e4707ce2504701841f0c7a513c31094550c16295c52c85450406189c6c78c61089a216444a88f310fe117c32484f3157d381e387802f0eea1294288850f0a6618f4703843306be514410487e322f61382703c7e30fee1c3c017836f022218f4188830b062a513c3ba8331094a1444287853309c2013c02a8e4728920f9c9dc917b28aa107c52b8a5918c2113442588950426))))) (q (q (q (ReplayFast.packedGroup 6 0xf5c000855b0abe37a46e181f72419000600483d7000e169402387d112b21f9c0008de910163ee2000c5830b5e237c46e9129230a168400092028b5f16bc49849599bfe39e47dc8289028a3a6a498c0470b4a24c42d845af8b4a01cc6ff8de10512160c6f285af0fce18f423887790ff90f5e2fe8499000e169430185990d7e17d42b880470fa2103c20a82450342161425083d7116a232c6ac855b1f9a28cc4ac8ccd034a006c9318bf69ab33afc72d8787076a3e82004c0070d7e1f4403a92550012128445a88cb12b2156c2af8ebf1b861e1c7d083af222619cc37049598b4a011c7e6893192621f9a004c0070b4a447c92a8075008e1f4420c840f094637fc6f4855b0fce0024498c1df0136202e0a289308013160c004880a9263011c2a0853f02821ff41f2923e894701d47dc83c7027605149198da2800f001c71c87d50945142e88f86bf23f5128e0038eff0f9e3c020f8c047074a07ec9f0819a805b1a543c389310dc9001e299850b03e200b400387d109323bcc77c84dd0946399c29887fd051211c474644a38fd649dc746874b1cda3bd20f8c02d0fa21264251850b09ba011c75586950d8e17d430188050ae23bf4372890b121244a48c28a9d11ce372c6f883a503e1142e3f1802c89471f8c779448d8fd60c4c93a402d800e1b1c3e88f0f1e023c6c761869503ea3c5c0168e9f0e961b9448491850a1649240338db0805b07d478b87eb005a19cc39c83131cfa0a2c2688d58805b00b46b38d9109fe45e4451918511ce380424684a3227a39f2251c28b1ab205147dc448d8fd61fa400b8047233235641458e7c805b00b401d825f05aa36420fac7eb1cd9001e0fa848d000e1d1439e8e9f0e2e3c5a003c0070ce607d424686c70946447c372890b22521b84481cf1d1d862a746ec46e180a24a6a251c4990fa212343ef87b309ba20143f3448d83ea1ecc39087d10932001c37086730d8e17f430187e31d56166434a848d1dea1cf4372890b121244a48c288e71be201fc1e391571b962a743ec8efc891b1fac38a41f58fa238a2003c903000e09143f487eb0d1a005c13080610fa238a40fa84d10fc635620fac28b0fc60f749038e7c81cb1c5c71640078fa21abc0038e2d0e7a38a2003c7d112061acc35786770d1e1b1c20385f5048a001c7828eb31e2a1b9448589092252461454e88e7242a37446fa8da900a207d40ab8079005602946c2803b091a156411180e4800f1acc34789030fa2001c3f18f0e800f1bc436384770dca24248c2800712021e1c3da84a309a23542003c6c70dca24248c280072491240e36387b30fa2126423b85fd0c063bcc75585990d2a256435786b31dea3bf439e86f10f0e1b9448589091206461411f88e71cce15b46f849598d2a1fac3f482450d1a256438a8ef49ff33e1c24549598e7a1bc44ac8a3f0f6a3fe23e8c5350fa21aa43f587e9048a1ba43468017146225cc044924187ce264a3e8c6a9027a134c3e88d489157106420392408fa334d434d87dd1aa234d435487eb0fd217d430182451156355436787d10d1a15c46a0855b147522ae6a88d350f0e22ac9508d209157354454e8561115504f63f5813ca48305040a282eaa47f1064203825b04c21abc175486f9cd60a1c748426f90de09ba368c2450d521b427adc0351eb529863f587e908fe298291bc4f91a0d483602892a68bd723bc31785ea8da31fac3f4847f0da1472602682d522ef04d485a47178ee21fac16b8716a2c31f0c2cc515b8b8a16620f8c1f1238d1a6634c855b09f2121a88fc6950d263aea87dcadf0e062b42828c43104393e862c186c70f7d127e27c869b093e00042454f55874a4772797d3bb05220a2c7f94ee182d64eac9474e69885e0da42394e478e462452711c43f0c5245ba350c63508a645a201ec03d0d42094a6f3c3a724b9219616a8de68d971b2c43249cf89fe00ec4e74e198082094a6fbc2bd1e69365e2b790e29b1b50c49994d4b8c52192488f88ee94b310c45fe44bd8c4e12f2508d24b0c890f0622983c093ff069422282c69383186c2db90fa937f176c8e449b5a72e1c543f5924092ef345c906882292830dec9f948fb8a6245da3d7d3ef08cd12161a793ae832710a4109418180f6456a055c44b099d029e053802f07ce10d429d819308e21dd41b2876307ba1f8c05580d3019a04d453192610a3211a40be81810c7608d40408484830310d4930846902fa0e9428c823714c63d54103845b223606049a540ab886a052411181010cc6116c0554193805e14ec3f087e303263cbc1cd41938fc21f64017853b014e1dfc71180d701a603340ee8d69029e03f40c945758af212d42ba47698c3249c23aec61f1b19178e03385e28e6b109470c4231888a08c237ec17b1cd115a621787688aab10a49ca438f871e15522a6c7351dc11446226875c8a1f18bc9bb438980f23e821c3c47511f5065e10383a5246e365a0c9c197086a389c74583ac814f0f74017853b03261f8c053875b1e5d029e017853b0fee029c1b581930206040422d81510fc23d546a54193814e414401740a787ba00bc8b083650eea1dbc3b183310fee0f9c29d87d90f9e1f8c053810101fa03e47aa8e472892039c26f93fb09c23724a0e850f0a22189c0eb89bf1282064c2208467112a43d411783890e1e124c1c3802a871327042d589768327) (ReplayFast.packedGroup 6 0x3d435d80610e7a1bc4348813d12162424894891d1c1e00241e783ab1a6a35442518a9d1a32096469043cfa44635e21d5c00922520184348828b1cb639dc2518a9d1ad636f412cc2d51ea904f603086910dc903d60308691000212fc7518e8509a23b1c126890b2252468c25191f71aee371416a83ab23ba3b4c1c9855b0f3900b603280e5097e00b41498d34805b019407280610e7a1a444e782931a32379c6a886bb01ea156c0168d550512449c69640f589763502072c0011c35018600080e51d463b3435787171d0a03d4765813d1a72011c130839304b23b443a28805074a3b4c0308dc484b31d5c0fa413d81ea3b2c38b82931d0903d6357813c81cb091436880e51e0a1abc38b8a611d2239ac14384bf1a8903960728419081e03d470782891c1503d689d8d7880cb00041228ec50da23b7c0328ee30d5e23745308e890512398a032c0011d8a1b4476f80091dd201941598ea70d2a03d4731857b010649141d783c91bda3bb43c386bd04b23b9c4978e890e961b9448489390f7e161c76d84c1052634f212cc695093d03d60008ec50da23b7c0048ee900ca0acc7538695079e19cc12c80f508363b9c24fc6f10e7a0934384890a88371b4476f86950836242c89484a31af60b541448e8888371b043f586e50e761d2c14587391d1234f41ae8077082b07ec04d40f5879e096433986d11dbe1b0434a847f0fd6106430384150c0609146e38a9d2252242c372824d0e761d2c773828b0e723a2469e851306ba0b5403b80af1f7203d21e7c6d11dbe1b0411f869508ea11fc3f586070fd2106c2fe85f5048a1b6c370868d1dda371c36b8787153a43b477340098fd21acc1d587df001101960328d7b091a3b8c1e78af91dd112363f59010879f3a9c27f83cf0fc63bba1e7c7971d4e17d43018edb03f315c40cbc55b19fd0196753804d23ba097c1c986b31dd20e946e38ad70f0e3bb43e78eee80c31a5454e8ad7225219b403240039c66128a000c5a103f2000424c87eb0c0e1fa42fe82451262000c35486cd00c21a3400b91c304c2065c37787390a2e040c7d1831902220f3c74a8e6f050e35241f3809a879f103c27c8f511375065e3f58e70800707e400184f909f6065c78281dd1b01065e0cb893103f2000c27d8d6e832f24c40fc800309f213ec0cb873b11ba3c146c28d6723921acc6d4850b0fa1065e00084990c0e17f40fa8f051b0a2fdc6b74003926207e4000800303ea065c78283cf1d221d3468343cf83ea3c1434d848d1cd6237c8e48d591b01065e0008499032e135c26d8047120601c409c83ce832f000400181f5126207e424c88ab1f46202c91288a3114e46144648919233a14b43a48e6e800724c4000893b0006077446e8d811b22202c6ae400392761cec49881f9000212640cb87631ae63c147488d810006369c7d18e6b050e20046a240038d36019c090852d0cca231c46280030a3a44a48c2882b093e03cc33583330e1535ce49881970ec624ec6b7c0010932181c2fe85171017000424c8fa30ea6202c72b8293100234b2405c00109320a2c1448d31100301c4099880119e91d4e6b782891ad5065e49d89310002126430385fd0f0a1d4c6b98d91032e47246b5828b101634620cbc419081e366c6ae828b05aa34748ee813f032e03826c8c4990c0e17f47284d738932181c2fe8d8117ef013416a91770a2d24ee39d893103f2000424c86070bfa2fdc3a9893b1e0a39ac34d8d59914a128a49dc93b03f12fde0fc873b07ae24c435788dd12763a445fb8da71f4639aa5fbc1f90bea180c1438d45100a1b8478585791b9e158467f493b8d7e1a544a54919824e383a1ebc067023624ea0fcc00109321fac0fc8eaf0d5224641eb8eb2923307e475780011d4e12643f586070bfa246439d873f0e9a3adc74089598d9a1ce418c851692332464498c4990002259248cc9030dfe07e475786a900023a9c3f584190fd2101c12286cd0d1a005c12f89191ae60bac27e875f145124660fc8eaf0d5209143f487eb0d9a1a3400b826104be3e8c72d8061083217d46b38e81050e34d40998cf5221a390a481c00111bf1264455c607238107e60008ea70d7e07e46d087d1116e24444558e8111ba20a475948dd8fd61abc16b871c91570a4c3a78d35100a447c37241f98d7e000475388ab1d020a4c144874f1a6a396c0238071100a483c88f8ebf0dca24248c2849b11ce15f42c18de91d5607e47dc8277878e09da455c6e3000212644058d350516396c7d189649017011c475880183fa135a3e8c06724911d4e7d185168b5f101c2fa83a503f607c40cc813f044516860008e1e894700ec48c43d78e2a1d4c4b243a7921624248949185093d001e3778dc88003001c2d287d10932000426e4009874e4b9c3d84001900a1f4471480070b4a180c2fa8571008e106420786bf223e000475d8009094237ec2518fb91cee05141448e98801322c48948b251baa1b841d281f10d5e22ac9604001800e169430185f50ae212642fe800900020f5c0d085850b361f3c2d085af051239f22d7ce810ab6342a2d0c6bf000e128445891290b4a180c2fa8571028a07c448143d78012001c2d286030bea15c4023800707ae16846f0806d051237940a281f11b6a20048fb45a1808e14d47dc43d79bd2396c7dc8289028a3a02000c009000e169430185f50ae2)) (q (ReplayFast.packedGroup 6 0x3f2a2bcc47f08fa191c324852109b2123623f847d0a4215e424646998b4e191a337c5250c91062e0d0864c81e3286c0788a3b0b5a4902078c47f08fa120c3d680f1115215dc2f789ad02c2062c8718993109616ac8788a470b321ecc18cc6272665044e997866f0c661a1433b847f003e005c24080250a6223ec28b852b0c1a1874073871501ba1aa408983190d3219dc00b82e924520982354c6850a621984295867f235d1a6652a8973145e26b44f285270fb519be31986850cfe11fc24085390a2e14ac08187388cdb1c0c7b7466b803e005c8d382b88ccf065c7ed4665851e0a04854465588a64aba329c45123191946493882f01e5193e30e865c8b5f17bc23445a18c52111442b45798dde135a0eaca47132600a400f89cb03aa069c7da456188b243f2295c633157514761ac8466897709041218808879f0f3c70e8e1f09764152285c6ef0a663722283c535094513fe05f92ca897719543289114894711fc240863b0202145a216c42d08e5127e2208462891f13f481c448d891e28cc51f85ad0a5212344c4448f8b4e16ac51a89870a52123604c8968890f106c5128a290b5614a44c1809912cd106e2918525147e25b42d5809913150f3e32c8e3b0cb2193c3298e3d22290f262b0848e878b010c6f543ab8d7a3e7a193c3c522890aee0a0920a84b310c499d42378c6a19720fcd0251e6204747c941f58862244a0f8c69b0945065e0cb8fd90b0e41120cbc5850b063f8a07ac0f51f7e156c7e340f58abe157481d40e58c36196a032c8a5265100d637b93f50e2900b602a800113ae4ab2004d1a50f39000e34886e52546199a000c0012552174400086b500aa17d43018e4c800300b429080e5001235e40418259048a03940048a610d1e000c3688001005a01947578e91006a13e424581290e9a200a032c24501ca0024530868f0af6000c000802d0e9238547ad912912160a4c1e48e9b0d7a1b92004c00101ca1b44004886f0516382a004c00301ca1b44000802d00123abc01a869b09f2122c45388c900ca14ac296863d0e763c3c23887fc80cb03943688001005a047c0928da723923602004c00100120a2c72d4009805a000c00084f91eb644a4485828b001220a435e8e790faa065a001c0e50da200040328f0500060a2c737400380ca039407a8f13010624bc00140f58006019401680e501ea39bc6bc87210a4208da07ac06501ca1b44782828b0001019646e8003800603943688001048a3a4474a828b0d5e298472b400381ca1b4423f80010fd2091414982871e0a39ac0fa848d0dbe1c42000c02d0a42000412280030d521b44751806501ea3b3427c89650fd61fa4366868d0dde28a207ac6ef03e9019600080030da20194742802d0e761d340fa8ecc80cb000c00086d11a724adc1598ea30d5200b429087eb0c0e17f412288dd1ace3b346bb869b09f2128c453891700ca1cec39f89591da101963f587e9243a3b44366875f14521a32001c0011c36000c03280f51c5a11fc3f587e9048a1abc46e8a610d1a1b5c0fc40f5848a03d475986af11ba298474082891cb503d635d802d0e861a54372890b225248941228e2d03ba1abc46e8a610ea50196001847f005a1fac20c87e9081e17d430182451e0a3abc6a281dd0d5e23746c08a610d1a3a4427d8e6b0dae049c784832705ee2a9c26084ab01323bcc63a8b010b5200242b88c728007000c07a8e291c2a00b403b852103e235e4260806504b324bc11bc311046d01960f88065048a29843598e3480cb09140f88a610d66180c2fa8571005a13e43a486ff0a4209643bf80651df1096612c855b1c4909666bc873319f907c601684f90e921a4437f847f0a421fac3f485f50c0609140f881f90dae1a3435982591cae39dc2608e670ae21a642ad8061114e33f433589170f0a1fdc385834719b9096636082891d3201842608e8c80c3018434c41f99ce60a2474b41f19c6200b427c87490d2207c470541979cee17d43018571032e399a0f8c6c1048a1fa43f5847f0dae1a343598ff9007e00ec2608f87090e15640fc855b1b16375409f81f083f316bc6e540f5800611fc01687eb0fd209146a28d4d1a6a1a443a486d709f21a343598d5101ea34640fc8829121624348d188c90e0e19bc12c8d2d051234c416a91dd07261e6a12cc083125e3e8c6988d1d024214b20fccd450d821af469691271aa903d627c87490d2248944539129122e242c372866b0d821c2c69682bb010624bc6984003805a000c6a28d350d7603d469881f91a32018491241f9805a1c8429091c9046d03d601680031a6a13e439f87210dfe1484198877f1a0d000e70a800301ea00b2030d12900c103d627c86910e7e1bc412687071215018648588288007011c016873f0de21bfc757869b09f2018474880f504be359c15980031b0103d635984c11e1600b475784f90bea180c0fc8ef280c33abc390802d0a4217d430183310efe130477980610d663c2c2b880658ab633f2030c02d0a420cc4390840f048a29846a98e6b125a0bdc63b402d805a019403080010fd61fa42fa8603048a03d47518ecb08ea1a6c35492a1001237142bc8ed3153a1584451825914761a3212cc6b90d9a1b3c3698ed11daa397c3788787047e240207ac6d11c5200b601680f500c904f6039908881eb000470d85071c6100b6032802d01ca) (q (ReplayFast.packedGroup 6 0x193435993328cef1164966466b87e2476c17c8f528af318e42b0452b802e286a283c7550a56141c00b89b9089a25fc017847f090214d47a68519142a1f6c07385ab1ab514ae28387db08fe00bc29a85190206039c31389cb0cd60fc448b8a54826f191c2d28578804b1484295401f884a127a00bc137002e0d9c2518a4d005e007c4c186270cee00944b3867e8d0b039c49c467f92ca19aa33bc6770cfe128c526801f0c4e192447990f11306005c09b802f0d0a34a497c89b28d0b19dc33f84a3149a189c32488f321e2260c3448d290d091a2633b867f0946293428881368d0b43d423f848112f6113428788230c6e27b233fc017026e128c526860d0c2629944d646778dfe295400b847f005e148428c810301ce120428a8623003e19ae4e589f121e6363a00fc5ff002f25cc00f813706b619ac00b401f803e1bfc4b68a54803f26242518a4d0dfe1604313802f0d0a19fc33b84810d12081c00b8b3327b61f6c34c8648802f1bfc09b842f005e1a1433f8677003e005c1ad82a712ce1c54368908105cd26264c486ff094616045264989930626244c5872313e1262e4c484a3149a1f6c48a844b13e1262609b802f27f9261e1a2844b2601260e37f8a5492db128c52685291e9200a44f8427b8c4e34a2014c44b1c8d009609b802f0cfe0094228835b054e0f7c6ef40258052007c00b802504f525a67d9941b2185259e228835b12592596073802f13e224e6a15902a8dff0fa400b867707ca098400f8965013619fc09b836907c224e48a186ef0dfe3cf24b2c1370fee0da4017895c92bf035c172495d8a821b3a4acc1a50b4124e609b83e1005e19fc22882a71bbd19be313866e918f14ec28c448782c2084a09bc8c7026e0fa42438521094629344c98973135a27943099371017a24364288835271904de2188487026e14d4486413792720fa42438029002e04dc828893b87ca066a49cc4871272187c890814108fa120c2e885710fba303249cc61f086200946ee491d889a208a48ccf4505060a4485546bd8d7a4022486c02f08fe00948e78ddc8d3323cc87a869891bf4ffc8a348dd82060ca2463c535090d1b3e3778782890f1a1433b86cf0e32121c46f46cf805e1a1433b871d0fee37f234dc69b139d121e2518a4d005e11fc240847d0a2a198c28c863b0d9e44848fa84db090e1bbc463448788fe00bc28c80e7090e16942518a4d0fb6518a367c47f005e146407384810a2a18ec24385a50946293400b802501c63d243679463118f26ec29189c48d9f231c243836d0d9e13540a848c788fe00bc28c84810a2a18ec2518a4d0d0a19fc33b86890b022ccc1b186ef0d9f00bc3428677268d121e23e847f09b2135c95b84a3149a121c0038580890f00bc240847f0a323d3423e84d909462934014801f002e0094081813904f6511448b8486826f005c012813701bd106620c86ce805f00bc3aaca4d0947175c08941d5851a0a041478f4a805f1f6c01789190c4e2432017c3e90946075400b8025118e114c017893901bd00be3aa868503aa24ec46384530412128c0148017004a414489085f50c3e066c0178e6905624882017c4530c7645a47dc802e8eab128c48c891d03aa005c01280dd20aa1d5446e493b8e660752251c91d094524c63fb8258921b24343244919923a24c4251c4a3118f24740ea87210e66231c4dd89b30c222462463c627123a0754390847f090211f42419351089a255442f822f01ce145c31b89171ea618443078f49144a288c41188c692731fdc734493192e6149451749279b6e1d82486c1d50e4223cc878890c8daf1b5c2aa491d8a66075237fc6ff12e5158607f85609233112c7a989178b4a001a486c7f10882112c39989e8920713ec27c8f6e920310fc24248dfa09a29544f28703145d237623e8653145d1a664e5869912e5194e819904f209907560ea85d70ca51b3e00082e68ca729343ed867f0d0a1ce4367865303aa169439089cb119311347a948b98132053a137c26f1171231e3ae89828d9f14c436748ab82d61da2367c67f0d0a1ce489a8a4d0a4207542d287210c9623cc87886ce8da3000420c840706b60b9a34cca471b0e27c2329c47f090218ec088851688370d6c32941d58e421a1433f873903aa44d40898a4d08fe120423e86270d9e255442f88930d32184432386490a42160426c8103083618dc28b469982262934313847f08fa120c4dd844d045a06846a38a251046260c3ae8a230c1e1a62367d351139507560898a4d03aa1604342867f0e7244d43908f490c4e245432483ed089a23d44af89971afa26ea2c0c6d112da149451441d5890611f433f86850e72040c23f85351122136404c85810ae644d424085170c6e26b436781d48b0300a400b847d0906160493f46d18a461b42453c76121ee4e82452c613084a388a437c35508ce22744498933145d215e46088f8909b0d1c9d7482fa2d6118a405d44b11e9200e0b8871690030a0c7fd47db8c2228ba3dfc1a91dc11e761278f3a8eaf0004840470b830e1754385475388fe120c384471781ea3f0a385c47d09064212384c63928691c1e42682128dff0cf44f846db92521b5e891864a8da314a44b346cf947605ac4c946cd88963d4a35ecf390506407235cc47f08fa148426c84d701321bbc4ae8529134d1ace0d087b30b3d1aa682f903f0aba) (ReplayFast.packedGroup 6 0x27da4b4c72112d20be417b8fb086370c6c30a49f993f22782504c53f0e3d27e65288703145527d61448f4092fb3d7483d497592fa05c44ba49d18a6247624d7c53f23b1268e0b489a28e2f1fd48f144d38bae23ec33c8015092e186c30e802709a600540ca86790d161ec44d78a370ed61c5a4d7c4d3131d200e12382451335134e29884d30bb646ec4d444d39006134c3fc8a17084a0d4c2208465112e20dc7648a2a93373cbc9dd901305063ffa269c5db0cc2091c1229009203a0a14141906709a63ce2185c6870cf210dc38a830a930318cc967480392de27e42ed8679002a009c34591f1092e186c30e87b1146e067440189a892f31ef488447bf8b521efa3b5c16b02da266a2c2c62d034e2822227c35908bd0e1e4048d74865f10a49fb40698b32166c3d981a12645019608a8065075e0f844e9835300d20e1c4d7832f12f202242c24065889e04541238245075e26046b28f5f1ec2358c1a48069050a0a0c4e883791eda3c7c26184cd09a61dac7b38f651ed201947b74981822a005401180de9003045c79c477798c22252237d43908cd113e08a83af13c20d2403489e1017a03040588115048e091422783db07be0de42378d45024a20043bb87711e5e418415e8ffe9003091c1228801201d11be0fd81fd0cf200543458245134227d49b6824f0f62287c8a980f51ff9113e0608115002a007404d8d49089e11bc4c080891a4e349488d4d49822a005400e809b01820de46a2808913013516123824527763ca43b58df693a3113c237911a8b0b005400e809b0662351479c432f86620454123824907b60f7c4e8836f06f2274c22a843f0842117c44a90f50e660cbc0738d8e870f115c1f18209022a005400e809b12f20224693911b08de50da034c247201609147fa82472306005400e82831e5a3ee426a809b098613347eb902503f6408480f80690b0a3ef435183869a8b091c1228f2d27761dd41bc4d4180f202044484d3da1f62a8269cc32b278a21ba69ac5ad189934c600c800f01b934b66cc822c957700640078aba9a57186405f8d4e9a4310f419a8bc29a3b10fc1a08db70321346622c894899df18442928e2299d3069c2d582c6981b04049364bf788b203fc1194bdd8ffa40ba50dc45914352cce7d2851903422c6e3908e9c95af0cd48c44abb8c6a25b407d823494c316ac3234a558b8a47b2350c4310c3a4ae43508468949b18ec523d0fd245621a251fc625134d28ee2a981c70b3928d62d588249467184c45646a18d4227144ef4a2f8c5206424f4c425017a3a3c79f45658aca27a44114a29894a351a15cc2a7064a446415c82e4944b0a9c0688109269d194632887288e0f1094383801e942b175c50a4a238a9647b250dc6351292001c8b44a158a621982504c43f13fb4eb411649f18882133a4f6c1a7247127a6468885a93cb0f1c6d142df859e0b7c20e49d7812e024401549cfa1ca47b24e5c7c5038648d2076c6bf01d92716052804b000d26ee87e89b987fe088a3c6c34d1bae4dc22b3c78d0ace1ec24d9c4410c564b942c8411fa0a63e6c08f8f36935b04ac4198214934f183c32349978a8e18942c6493f8c6249922c4c8e70b1224fa4c9c6d906260c9c13c4007800e43fa0fac00703e90f0600383c09317001c8e84989800e36fa18ac0070629260e0038e8a92ff001c701497b800e389a4b9c00717b9072e00381ca8f1f001c3c7496d800e39ea4b3c007234125960039262929b001c9e04939800e4c22395c0070e55246e00391e6922f001c7724913800e394a457c0071cc921be0038e0890d3001c48947db800e21a2388c0070e211cb6003872c8f3f001c9c9475d800e44da3aac00722711d4e00393268e17001c6954389800e0e2235cc00724f91a3600388ae8b6f001c346402b800e00aa2c0c365065114ae44f8f888a17329c6128703196d128e21f84250c26085441b879f1ae912362a585b70ae1120e0b5821089030d64294916e8587093c161447f800e034c4a6447d868e0d54622420d9236083215cc0070d5e360a02ec00700ba0ae2106cce919de16a458d40f18a6a1382017d427005e3ccc1439012805f0a4c1448f2a804b0d1c233401786a6119a003c4a3149a189c012847f08fa005c47985dd005e184c324852109b2001c04c8580805f128c526802f041a009423e84830eba26b2017c0250bba005c47984a3149a189c017847f090211f432386490a421ae426c870b1e9a123200bc025002e1774285401788fe009429584a3149a43c418c87b321ea03c432681a1246a177400b41378b12410200bc4a3002e11fc3fe8a470b0e16248644041847a1a8c02093348227108499640f19396009409b80f1149a173c08940f18a5603c43a986d081e303c44d6475381e21d4c4d640f181e204da3a9c755004a1d4c52347558b4a14ac312861310de295400f8007113a19de2909428826f00942518a4d0ea6189c106813711e6291c87888ed26222822283c2a70ced0f3e07f938681e31c2c012c0f1149a044c1e780f1149a00bc01240f18eaa141c2d2801701e11d564c9852b0a0e169423f84830b5627f452384210c4e1104231889521e219fc99989cb0f6646e237fc52906b246c2283c0171436141c4b9835308ce227444987db11591b4630988ad0d6745ac00f4699854e0d7419546898842118a33fd0f521e2)))) (q (q (ReplayFast.packedGroup 6 0x1282001c031200e00cc79b828f205a000c02980710272105202ac03309723cda019c00300aa419401992a1200d00ce02a9065074e00cc02a906509924174043828d050640b480d921b24123e6c2628fe3023e0794432805a80ab0154018c03100050156148900680631ad4370402d8d7e04848224003800600b48168fc91c6e38e4042901b09963cdc02f8031200e015435a928b090636c46b3825f208a01ec03f8f7105923e6c7f18993022e078425b405f8006132c79b805f05224192250c285200d0216001805f20ca0a2c2658f368007017c8328e3700063cdc04290450942401c241828b2035128602f9065000609de1488f3682431b0435d901b20de020c497408580be419435f8fc920ba000c79b802d205a38dc148900700aa3a84839855f1f9e0a2c7f1901b00fe36c2001d05d0006401c25c904500be419435f8697005a40b404288b712221b94142901b24ee41bc3a18120810b017c83286bf009200b481684a11fc63ee409c87d11f35000e485802d205a1aac83586b51ace3dc4042804904be0acc02f9065098e414c3a486bf0005021627e8120805b017c83286d9200e021449090450d7e00b42be84c720a61d3c4ee849a805b02142658921010a1b648038055005a3e6c02f84c720a641943a7904520ba1afc13b8fe30942277645b8911253a20148394277a0ca3ee40fb82771b65248625c8085810a3cda36cc05f051e4192016c05f20ca00b41479006805b1ad402a805f20ca38dc0428f371b8601d40168757208a1b64033906f24921f5c4598f71124207744ee906a9b87017c8328db38512406a090c4c720a5021602f829320c9017e1d38de700be3e6c0338085205a3f240908499099a132479b905d00620a1c0f3901b0116207c8c2849d2412065a042c4c9010912de937906e810b02142668f36810b417402f8fc90062079c04284c51f36021c08f83a700b7016c045881f230a4674937901b240241ba042cfc920ba079c018805f1f36016c04380851fc6020403f90452036131408f9204810b3f2482e81e70062017c0d0808720ba219425b808490cb3e6c02d8087010613148228197023e48c202fcfc910ca003c03c807100fa01ec7f18f37208a406c0f080311bbe401c143902d238628c4264905d1bb2017c8c786ca90cb379471b8de1200e12dc8228dc3203601547e484cd1e6e00c40f38deb205a470c518929300bf21947b8805f1c6e022c08a81251b6645348294deb9bc2401c2668f371c6e370c143901a9bc3378480d921b205a13341468f369bd33e8c8374de7898a414a6f2c4c920b9378614290651bbf13341418f36921712e482243a7896e4112076c3a701d91b8e82e86e3207a242c82284d7028a377c80d927720de1afc6f080451f9247dc4519185094248547f18f9b062227926f0cfa91f72077c0fd8fe31f9a15747e44ddf8d7e0a1480380470d5620147dc906b20e63f8c2ad84a11f9a22c40f191291f9207c41d28f7105aa3eaa485c4bf20a6242c80d86c1050a401c355880520d60184839490b80ee1a5493b906f0e861aec4a586e51ee2242c177912923ee07ec7e44dd980f201f40cb4dd586be44624dcc235046617bc4dc4dd18026003c0ec4dcf8132052a6e5c42522d9372629093ca9b8f109444a889721ea20dc32681e3042536f62218dbc8a1b17ec28649978b4e265a16fc00105bd371621088a68907000495643c98c2e120a01fc03f079134be3148d2e9b870004843413d808a04f251dc63914751a8e3518e18807b0e5c01e422b8c5e08aa20cc40708311c36104870c9b7f36ac89249398c6e24e26dec33b1c89262e21a898a862b1cac18a4db788864d5a6dac0011e8d36ce0008db29b63000494a4da98a9616e45144da7887e23a26d0c82f0c8d366e1ff869c92bf10dc4af4d9986f646da6c8cd8f05f24d42450c247203a091480482f705fa40bc7ce813905063ce2185c30b20e20c2c4504487890e285a450c7e11a990c2e1ff86870d02008c6cc8d9111421ff450b848706161f8c30e91f11bb9366634386812359364634386812336362e1229009048e4074140902e9b0b1a1c3408247203a228480b4d8386f60f0a342c68520563e6417b8f8a9b0318646a74d7d848e09143f091829af710fc7304d77868644149a94d73884a10fc31488a508ca046c7094d6f848e09147af8f61050a3db26b5c4251b2d1436300850d0b31359622094549ac710a41e549cf894a273a6aec5291c8d3566252867e9aab10846774d53894a17e26a6c247048a405c801828520c5287e21286190425263e3918e9c927f49b400e802702921464252809903b11f1e123824509671f844cd448d88e24072243c7c70b82354c4d4842509a60f74502843b090e117c1aa835314a2150c4b7448789a6287c4c787c70afa26a42128895112e43d441b8d4d0c361eb4246893f090e12cc8d589c69aa7287c4d487cf131e354451b861b25f9354630b816b0e0d353651b9299131d3526124824b1c5e38c420e4d4586d60532693c1011a4b14e449e47c78f8e287e1f384d28f8f134c340868b143e0f743e34a1f89a6009c00e83dd03b22814521898f0f7a48ba4fbc8370aa9270621292b32531268e6c793c926a1121e50289a9148645c44e085df090d261631387f0841f02f410749758b5a269a3b5c76b12ea26123b5c76b1346) (ReplayFast.packedGroup 6 0x5439642dd802a1e7a167c0150eb90af600a8754857700543a942b1802a1c2a149c0150fb509e600a838884bf00542db402b802a00aa124c2df04bd005600a8d7d049109de10e821f07fe09762f79168849300546c542478b0642ba122c4211ac9047e2259102821f187498240858fca266a019d17121ee4382013c4211af5008e4818f64803b194c481848e802b043c00a801d08e2121c3fe401d88e2008c3f193490ff900560118247048a007413c8014803b14d40114015821e1a1c33c8715048e091400a8293099a09da00ac01d010a091412482ed0866047c0118247048a04e413b8015004e026426184d5032a22448728fcb0ae61daa00ec10f00461a1c33c801d004e0a4c0a28139027e0ac412e80990986135426687190fa6273c48289f921ae3e0486390cb20d600cc7f8425d84ba0ac215bd067050a407212ec6870cf21c6412e42b1848a4022149c245048e1af2148d1350bfe0dc2147c5d70cc109e609f86bc84bb097414290d31efe0a3c86d425d848e0a42087c02306ca27bc0878023048e091480e900911420a14838875f20cd043e12e8279004614ec1b6836b06ca0cc412382450ec61dbc3ba92610c821464149813f1ade35346f98def05620adc15d82cf05ba043c17e84fd1fe60af44ea42dd939a2f0c4f542cf887a10fc4d842bb80460d944d0899909fa043a15bc9d3133e032450542b1802a009c10f84b9098207ec47887d90ae10a4e3ba880284bb008c1fe869d04f214ec122825d027e24fc39087630ebe09846c24291a15a429c7bd828f857a13f44ea427d92323d1483f828b212909e6011813904bb091c12286bd0eea266a125c44b1ab9008e125802312de292412e80230dde091c1228277a03a0986804828520cd09763bc8775048e09146f985251455092e29e802380462942032c5d711f5008e01186870d0219e4345824b00ca09744e38209226a27bc39c87231c6241c4185898909a61ff212ec023142e25bc12382491ef227bc12e8a0508aa318444a801684bb18bc19882470492119c8b9846f112a290c07390f521e2318431b84a51b4a4ccc18b85f901b706849d3406586f2008e4b780231492036c1b9845100ca44d44e340658c4e14a4123824918c201944798a050c9245cc3078a4326e628da06dc42f06b60972011c02301b610c430e825d06b6377212ec6870d0227bc39c87230616352206dc96f0ff238ec71e80db085e11ac88d40db9352005401189e101b607c605e8f7283bb176447d411f848e09143e386bc821f091c1229001202a3e5c14282fd20c21d7c83440858492091421b82ec81071bbc2a585bb010647b203ac97300e9020e087808506be16ec39987c10f9e14cc08f80830ef5054e7ce88011ee5043e042835f0e66043c3778533023e04862dd854b0f9e47b208fcd690ef5043e252810f021202142dd913501da152c31b94130b324c343e2811f024225cc2db84910aed048639992ed0a99047e3ae913e810b1ccc0768637023e040c042411f8a9616ec194811f0af60184986411f865216ec3e2856d23f103b62a585bb0c6e12bc8b040cb8b76288a017c02f0fc240bc79c8287203902162998084813f186c98d40858e66152c2dd8637094a47b43778e4f261a198c3c1813d0f924da2041c54b24c24e5c49c40758c3e1d549b440618af60cfa02fc7830dee1e1202dc7f525c1015612a8982807f0f441e6841c806713ec58491fd11cd00c60aa80630ffd00b6031809f24f5003e2d79168800700c48328003001e41ac016906f00663cdc01f87450e8640b482984d10dc500ce019901b0062419471b8e3905260a44816805b200d00fe007906b0066406c0189065000640f403a803f200e0a3c81686e3098213440fe904520a60bbc7b88b2907ae228c7cd9185062249244f2806b1fc500fe007906b0066406c03a802d20de38dc71c86ab03ba1abc02391ff205a3dc41308757056e0b3c36f90451b6a0c9c3eb8da3063a3e6a019c03120ca0a2c14282891e6e401c355902c805b00c4832802d205a00cc80d828b050a3cdc3559006806700b4816803120ca38dc71c805b24ee09dc803402d8062419471b8e3905260a241478f372036401c02382b704f9003e0189065000640f4007902d05260a24147874b1e6e406c803802d1ee2032c34d8de91f3500b6402907300ea00c48328003207a38dc71c82dd04fa41bc35d802d208a12fc260805520a500b601890650d76000c81e802d20a6134415d905d03be07dc2ad8fcd1fc500b601890650d76000c076903c801f000c81e803120ca1a54007901b05160a1479b90070dc6011c40281fd098213444759073208a414c7cd874909f21f441eb88b11ee244a416a91dd007e0e947e4400f800640f401890650d2a003c016900705223cdc371807524ee07f417784d120de3dc4829873d1295003e001903d0062419434a8e37001e24bc83786bb0e7a36c40268f711f0e07c2007c003207a38dc71c8019001e01ec0418f9b208a4a2c02f82d505923dc44c9803303e1017e945825b04be0e743398675061e09e4158832680b71abc16b8e5904ba004400783a1073a4934187867b05620c9c8aa402d806200b4832405580c24172019c52f20dd00c63f09076800700cc79b8003099a4192001c0331e6e131c02a80030062401c147902d00b6054c80d405b8062)) (q (ReplayFast.packedGroup 6 0x11d423b4501a6f234ea23bca390c1e16b42d38991148a14042908627094a14cc23b868711ea192223bc4ff08ee081476b89c9134a1ff2280c6270b4a11ec23b8479094a272c503844702fe253c70b887e88eb067c23a89c90a0226442d593731489140623a89c926e61cf223ac501148a16ac4c8822126da02c41ff86270d3a25c423a8a2c8a031694054447588ea11e430885250a02215c32445739b3608822b5c47b08f20814971844d0fb5159e05281ff1d6a010c015417f8fde1fc43d987210ead02b61bd8068815318e4531854b0c3e081c056936908d215cc10f87a907fe101c249856722d202a416e40ad8c72152c0bf818f081e02b416e802b095a1b82207c6390a96187c103823521fa26ec16e840f248512d64b1852514190fce31c80fb046a1dac4dd419f833e29144d583f310d2189c25a89c9145a11342de899110d2189c3088753034a200225ac47508ee18e42c984c902c228e425a856a87e721a43138a19145a18441f945bd8b7a0fa450c45bd90d2189c4d5819f148a16f451c860f07e516f62de8e5d0fb2417a3e8c7b30195164e31c847508ee19542299051014a45a41e0804f206a164c818476b819a0b72396d219067d162e3fb8369281d07d62a981c702fa4a020cfc9ab03ea067c27f847508f625c45168a4b0a4a1894308858b02c2061c51c8a110ac5162e27f8a4b0c221894292847508f2162c32288f5117e140406089e3086e08722c5c4ff14961844312852508ea11e4402419f83ea162c110936d08020ffc06980cd0e5a13fc525819f13911cb637e80fb082a08ca2c5c1f50e5a13fc2c593c71495162e27f847508f611dc3e88161030605dc4e48a4b14721dac2b18a07119a234c3de858a909303ec4dc47d19392212406980cd0fa121266cd821c8fa31054606472d90d21cb4307861114411cb6434872d11e622b2396c62d040a11ec23c888e81f703ec396476ba70e0fe4396c0f700551b8e229839c833f1894396847b08ee067a364c459063a08ca2b5c47508f611e430787d083eb07d44c8402387f2115c30f823321fa07142fd847f004622ba1fcc0fb270107d637181a703ea26540d4899d08ae1b221f9c47b08f2191c1fc88f307e6223a0fac8690dc621940d381a903ea22ec0d0856b137a2124501456b8c4a1dac2b58611145922ee0d089b71402212622b8fa68ad710841fcc47b08f236841fc890e83eb10c40d381a103ea11a430f8861137907d60d081a703ea10c40c7804b137a088c229825c83eb06840d381a903ea4a1c4e441f5834215ac0fa9423137915ae00d807d0ad6066c1ec8a028ad711d423b90310ad64102371c86510d226ac3718849147227244378a189093219451c88690c4a11dc23d858d1356236c44f84410d121dae53189fa8dc711dc23d86250b1a236c42482050dc61dac30689ab14324a240b081ea915f0af491348a382c2063c0bf81eb03420e82450c7fd00b121be218845309f513262188453099121a627f8a4a90cb13fc52588650c1e18ac23d8479121d219623a8477096b388470b84b51c212186229825d251120160588501117e495a401c36d226120061f08a068fff187498c476b88f611dc3b5419f8362357c0cf858c8fb71d4c3ebc58711dd132e21b90e701a211a406c84ca8fa322ec2b146e38c5a1b8c0cf87608f9305dc24147c788f611e431592e311d91e7e212856f1a2d1cae1ac8ece89ff1cac27f89c88e3312948f687118f9a137a27fc71109fe1c6460683fd0342175c693872108f611dc4d987bd140d1c4627f8a450b7e14fc08087108f1f1f3c8f44711894a214a27fc5310e56175c27f89c924d226aa27fc9710bae198438c8a2d09fe149c388475b894a351c6fc8fa50aa2154c3ad8aef074e125419f47758be228a23b5c68711aa163238cc5310e311d7e3fd8e688cbf18d430e865e8ebb13b426b84df00920b7227fc47508f23b2430c84fe8ea7081423d84790bda2184116472b942a1d4c3958a450ff228646e2917313f60f745034757894a48447a6465b8c3a196a3aac3411d9d1d4e4c8872b0e7b29148b9872d87c6281a395c5310bae23ec2f884a523da214c3d980e71a351c668ec8a188e231fd4529470d81320522385c4a516651b9612782948dc711ec23b81a70b191b8631c930c8ccb19944be46df867a31c236cc2a515b90e1e220829f08460e1a026c2a708020e2c1738dd5009a00aa35ad0f521e23642355c0bf032203ac1a28e748d430d0c452469b8cea1a568918d6285ff110c133833d05fd1a2e44f90e08d0f11e423d887e804711fc94f80ae803b0074011468182ee11fa33dc635039645a233cc34122dd19d6308866e8b6f108c6b245af827e0ab40574195805606540cd80d117f915c60288a3084df10dc11142378bb608da036c06d04de46722afc52926f914be37b93d680eb04cc9054015802a01d227dc0151499134e00a89c489a3005455d44cd802a275a265c0151435132600a8a46896f0054350447f802a11fa003c015000d07d600a81f4878300541e044a1802a262a18ac0150629123e00a897a890f00544b941cb802a072a241c0150f1d105600a896c87af00544b343d1802a25921e6c01512990e9e00a872a8743005448d439d802a245a1c4c0150e190dce00a8912867f0054457431d802a21ba188c01510d10c2e00a871085df) (q (ReplayFast.packedGroup 6 0x41c24187c926bd1d6e299875a903718a440d8a2e92172cbc2d68d0891873dcc16d902e917b3bec40c42bf91b2108421e829f057e504243cc0d90055210689a8c6a8bcf06cc281c84100190b1621185290c22030438188bd1266179c28188c3113e21e416248bd884623d447f88d9113e0b1616288bb87ee1212162c0c10e060b12364c08903d9084603f88ba824f049c1f488bd04222b62295c8ff084214aa007c459054e10dc402800f0d920c7420a926b21f9003e0da8177001d239e1f48cf291ab11045e18d02917b049c1f488bd024e4cc467988bd024e2b64689844111aa077630e81dc91ab2e8c3958d02917f10a410a48bd917a0fa409348bd9a222b6445f8cf29063184c2128d648b9f173c07248278c3a201421b829308d200643e44805886e3e323afc0d10be2120c20a815e8cdb194c40642d385920b4c20e451b8bde376a1adc18301b24142108c35319e5049e56c821119e60d4c1088cf30a3630046818ad9024e10fc767835a8a372b640938d03042233cc41384ff06b72e8c12cc61d00c908466818b31024e2b6445e8c0104220cc412c835b174602fc30c851b0692314228dc451054e3d449ff82651096085468b83ef19664b1c1ec8cd486b71144198843125ed096619e8c828423340c45e8b31024e2b64402845104b22e8c05f82110ebe344a108cd0315b2049c59888bd1802201412c8ba30c3202fc39d852704223144070871b0cd9084627d80e708a20a9c1ad916727fe1c84418884b1d3a04c40f0821084b3340c12c8d1311aa3144381851a91ab1fe496e48059802320c40288190ff6216441b92f3174602fc1e489811a1522f65988127096e23545d1475f8ff61d7c0708f728fd31fa48ac44cb82be00aa0cfc61d099500c60cf8030805b067c0164041833e0102408c19f1021201e0cf8806801b067c006480d833e22f2338c19f0ce1194e0cf880c803b007432948d58c6a1fe41f292cf03323f2c0b4816b1951146e3fc92dd279d13ee73a8d8e81bf0f1406f90b52475128e28c851b24b612a42758487057a5022195c4350fb5049e0938d1085ff10dc27d410586be0a9c21b8459041234dc6e68fad05de0cac69c810b020a2354725412785fe049c56c8cf30946239c689490589da499a473c3590a52233447349038e421e52473c62723521922466c6111a05128e67988cd1906128c77b8d0318a2184446dc34d0b6d23562fa84a0919b0d0445fcd03235219d245dce4b063e0762434c52910cb0d646b2485786a6359217fc2ff1a21107e0448f11056d0bfe56c812705fe344c20f8827a26a320a20fc5290896391c309860f0c762e8c2648d0a85ff2b64598812705fe0d8c20f8ba30dcb1fdca07441f89463bdc20f44a38a4a340a20fcc51017a0f94659890d0aa90bfe09384530c7645a487e8c8316622b641f08cd51c1a4d6c8c841279a22300431482ff19e62cc456c8127083e1ff46898e3b1c7a0d64019902f19aa0de418f8cb31aaa340a20fccf30c522cc43728c5106be215c20f84250842128c5d18cb311e6081c87a8753104e335242bc2a7087e4f4c66a845527fe0d4c95846e599e610fc3148b3108460d349e993af19aa225444b889b113a43d4878883710e2224c6d28d8f06324d449c489750342039c3d987211746342c88e8a6304ca32cc04486e4894710942108ba31966298c681870f278e1494322412790ae2b6208cc4a31ae60464093942490af30046418a2f21ea215a17fcd1116622b6417f845110d20d6c432486995b20bfc60088690c52344c6288529117620d447c89331a0522ee6998d0290d32cc449888690fee4b72434c363174631449c4884b10a243d443883811b1e335407383d90e660ca4659826501120d2437242ff96622b646008c831032216c444885d10fa113417f42df906e345c1f28cb28573446417282b9071a0b7a432c2a718024ffc42bc8f30cea340a367c7f70d9d202e479867485ff30041f08cd5034a2b6464180eb04ce3c1c17f48059802320c7bc8d129003130428c47db8c3a4ae4234804b0cf7115c33d80a512911f1e185804c8f834864886934d030a17c4068841504ba10240af848285e7216442d880911120bca3b5c44106862b6a11bc7f5046d1d5e1a1843d22dd0ece226820521ea43c41d9888a8eab11443fb91308ea70a9c22a831f1ea2373420c827306151cf66688ff484b31fec12c45ed901624ca2b5c44d1b01027e2e6809e8a03221443d843b0676099c78644b588fe3c6223dc4a5208d11e62d28500833f1cf425a85ed10d2189c0cf861308f611e49c888f50c921484101890f0b4a21644a789b726a215ac6c78da511de1c8450980e703421ecc28045ed88f611e4434819f2722110444b9186896b1d4c1fe88690c4e067c309847b08f24e4447a8649096a21a4313819f0c2611ec23c939111ea19242f68855112e1094220917b08ca049c4b8475390d2067c23d84792722225c00f88690c4e067c309847b08f24e4447a86490a42080c48785a5129e280422387c702fe284a39ec3e90bda21540cf8869132215541f289fa8bdb067c4348613040611ec23c86270bd91a1e3e187c104bd16f62a594188b2710940d8862d1a5913fe21e875488ef154c015419f89fe067c52544758c561e5210cc43701ae08920c7c219031e103c269831100fa1b820cfc9ab033e) (ReplayFast.packedGroup 6 0xacc2be806d00d728a4398855303be417c8238fe500d6127445888b5229616c40ce87cb20e90676465855b1f9640fc029819c844b089476e9384844b28a430286030be21cc425285f907a6251c08380970fa618dc11292a904f901b631b92970cd202a431e8e3b1c7a01b42ca86090372129431b941309d613b434389b1099a21e424a84dc80db19a494b80a9037e1294823905f038206e40d086372826513c0ef857d23da484400186c7093622d48a585b100da148429285290a2a2c6c5f9406da08e000c36381a120aa01b448c85f906e6025c35884c503e61aa2358c7e70d62137248cc3cd0e6e1bb49039067203a07dc1458f3880db45541bb901d205e2a042d092b501d601b2334c5c50cd1232e8948863153a00f481f92a920111cb657885ad17f119a6054863d07d612940cc86370afa1f14a09872d00060ebc94b905f208e1b1c24d88b1116a44a446586691f41245e292852919fa16b459041539a6201e40398152905f24643e8cceb0b5a2c72334c6690f0e2c9483a86b1207d1cb63fe8fca8cef4a0c28b454589be13643539152894301e489f43bf8c5250821d0d41313660e444e442258b36154c4a4418f92420e820c2c533094a24e20bcc5290a4a338a056c441105d02a62e2818f015a02a45638441151e2acc21084630c4e356444a40a9815217140c7818502f2189c2e294570f660c644aa88930c9214845478d1b01ce1c2a0c2c0a90b8a063ca2b818483a312944e54185831e2a1c0c287b302f33aa44368178830b189c68d88ef01ce255433b870a815b245c054c18527460efc30f85c5031e10dc05491b308d2065425680cb0c4e4e8c2a587c50c6e4dcc5438a851506110405640a9830a17140544185831e06140e4ca690b5a2b520c2c18f28ae0894313864711e623fc87a889f0a8a039c3e885c5243206143e284a103a207244b14185830a1ecc25081a11b4a2a3a250c59f139a12b4250826e844b1cb40e7818f28ae189c0c286470f6623fc44f82250fa32b1c220823b8d122aca112c5c50476268421b891b10da089211dca3b0c7210dc11d859f26f2273420584ad0ee60894057848e8e5b4e2c0c7872d0b8a515c0c287b3033647b20c2c4cf13e2111c55a4179886e06140bc87d0939b17c492949c99b8226c24e3c60f15a927162208688937b28c480284dc92e71ce401a897293731104225922c88231ff4720841128d126de0e682dd0d1a02ba48dc18d1235268606889a0923707340e3891a928f0cfc2a989471a8d26ce470804509b926c637486ed04bd26ae25787c30b3d26a600082ec9343036416e499f8c06456a4ccc5f3015d25ce15582ec92cf1294977494b8bf2351a16cc5c921ea43c46c78da511de0b649a84679884219e248ac4211f1121e60e0894a8fa308943b9c0d110f11ade31b8c670cde259c479447786160c5437586b6831f063c9b985c5031e24543e8897324324f1c22686290c7a0acc23b899919fe18dc4ba85ad11e60fc42678f5320be25ac07380eb0d861c843fe87730c812666337867f91fe227c00b4477a78e2c8c31b86290a4a19bca1288f301d62c1c33f896b144a12c423b49738336171431b844d0c5225cc4b5889511e61a2433a8975193d066e21b85f10aa609bc23480d9033525ce4b98525164525ce9e3896d8c5225b432447d1831e25cca1785bb1332217c4aa87d111dd26666c780e713322676290870a933318a432489958b7a23ca4b9c915031e295c4b9899391e625ee87893510e4223bc3d990f51b4a06846c780e712f526460d0873092f71294928491f88420d4c6774915831e25ec48a47738e761db43b9905920ae1bc4348891f0e5125ee1f385c90c5225ec6538421094a272c33f8ccb112a3e224bdc43704424f1c314866f12db356447949638d1a24140154915922a063a405c4b1246906463148f790322338c87a880a922b172421b822112c6363c07393c7089a3394292866f0c6e245447987211aa625aa4b3c4a512d618042874963a1ea23cc33a8ce4831f25ec4b3896d031e264453189630882189c96f848093231cec579863d0ffa2fec2d6831c92cf25ec4b6818f1322298c4b3499197ea25bc33788f321e211043138971180d25ee4b6818f17d50c762e2905e831f18f40c7831d0e7614a43fe913512320d646b849198e7618f49e387fd005244d42e28aff18d216b482f431d92f6063c9c5831d2432264489a8994863b25ec4c9831d031e4e2c48c8995961a32b4313897511fe227c62c834121c2324a4c9c18f13234f1c4c8898b19fd264621084410c4e262c59185ad1b41262e220866f11fe227c34449198c7207d439683d112fa24624c0c071046925f6205922b0d190c7631c845921fa45a40e3831c92f7189c0c7938b278e25cc47990f119f23304223897092e7189c33a864719ba16b458a49718b8a24ba4b7c60f0c222fb24b6c3e7122e2fac4b3cbf50a4a18445ea89658882189c210835322dd258e2108bd4929b00ac2e487cf1d51252e0dc802a9293133426e493f8d1a107249cd1d5038237e2498c7d309b91a9617282e90d4a4b0a0c7c4370c3e16ec137818f08d1128606884a0925f14cc0bf4921867e073448dc2dd0d1a241248cc90505b91cb60fa872c922f201448649138b9220149c281bf246a28ec8f4807d0be200ac052826e921b4e0c2049385037e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe4563809d0a9600e4054945b02f2029c5f586290b72192451488f3034243d46d240a78c7202a4053809d0a9644d49c585b9094a28a42cc8153237e1b1a04ec0a7023203741af806b248e34dc17785330139037606e8119015244d401c8627289e05e432488f3021244d401c82d917d50426313944f02f2192447a883711e643d40848da503421cc43d98d4a823304642e280a7007201ac1f38a5f20bd04662e28119014e00e403583dd07ce1bbc29984a509ae415495485252012107c58a4119807202a4a278119154a2b1455f81858a4600a208cc0a70232169418e4119815200e4a27811917d6064435b411980d600e4053817907ce20bc18e40a780d64a5c05380a90b920612053d29700d611dc054929700d617143778637014e14cc252866f09ae0124266410997ca2cfc57588ab17c5037601c8ac680cf135c02484de807309fc004806b00ce00e204ec7830f021b9c1854067a48e34dc177835f062a1b9c69f4039801209fc03592471c7a38ec18f82a705e202a408c896108660e4c2be863d0b8a129431b9047044a22c445988b710c620b4488803900ce027406e854b261a47b44da87b30be60adc2908f4d11223504084832312fd0376153809d0c6e38f421983930c42037412b87150df2067429740dd8566402417286a30d0640fa04ed02f04aa453c804828d1e71019e21982e705d6390c12a80dd1f3a027403380f28073411c1598331049a0b5c46190090072462c351825320ce40fc34789b1098a0f3486e424d92c241b42a689b120ce093435f8829138509fe004929700d602a469b924705de0d7c153863d0c6e020c05383150c42453c2e287c3095e267c908851f033b06741b940098b8a00241f3806a830b1bbc33781850dde19bc2d8400980d60e4c208847b0ab2152c3d6907504fe1cec24e87c526c2407437790670d82002494e449d8f5a491c304427fa3da09fc514447b823210440e4905e88231f3c511841101524a5c3778637094a14cc90889cf09ae1454a2887630939104603581190afa4e2c208905f0d8a1cec0e487ad20ea3e5480e86ef20ce1b0494e8909230a1b2c23d46c58d8a104482f8119094a0724370827f84fe1b1e80e87d320ce0a246b8441180d618f494b80a70c7210440e689808d8b0464362905f23da152c0e446c580d64a5c377866e882310cc04d920b19ea0114208466f894a029c334c53322220c82304c7e70dd603b418a4119823201ac23b80a90c12516c3d8945b1169182608c806b0c1211de92380ed08ee124418a4609a26a02a42208609084a245c054806b02321824212945b088216ec3d6854b1196365c2328161112e28a42bb8837038e0734249917b0d1a00ac19f93bc8c13516c3ad86270d8e192208cc6690d8a184c08c866f11ea20dc304466f8c2604643378bf48f63046421287b108821194434c359180d1ec63098119084a225c41b8ec910d22fca3d5cbf304962efa334c7b11dee1ec4220806b0d8a10943d588f511fe20dc44f8ec90cd211923d5c4250f56225c48cc35308c91eae3098433106e45ec87180b102c219f429085c50dde129497784d7255201248a987ab1e0638fa3d8d1350d8a109422087b1122f23d447f8837113e3b242328359068231da3d8c4410d8a109430988cb0f621192465c359068219bc63b47b18d8a184c31e87fd0f62171482f89170cf91ec644a90f1037e0c64384c7b30e611b1e47990f10d8e2ea2362c6c511e602a4a2787090f6222d63ad85c512da2d2a384c6c50e1223cc3d8d0f10882189c4b8470981521b145cf80a9226a1c223adc5290a4a2e52384c5c511e643c431e87fd0c4e0c643d98731037e417c2d68ae51a522b82363c27b16d51b16054944f015219bc5cb467d8c4e19222c4c6c70b1119de1a091888b2b184c08c455b8c26183c5c342b78c4e3632036c67d0ce61f0c3d887e680d70adc03580a900da165215bc55b00d619dc2e484a50a661bbc26f84d71396025c9549153201219cc88982b68cef156c03584a50a66171437784df09ae012495490091f520ada2adc06b0152156c33b85958b7616543629373150d1b16a2d854b0c6e1b14479896b17d51b1633786b1a6e62f8a354c525103516562ca8185810616ec31b84a50a661bbc0c2941309ae12441d345958b2a4dcc54745958b76152c31b85950a4a4dcc5fa45958882189ca2d864911e623d447f896b106e227c5798595065e3b245e646778ab601ac2dd84a50a661bbc190849309ad19a61a08c788b2b1a245bc455b815216542ad85b100d518267648bf48b63172431b84a50a661bbc97784d7012e12741af8763030916562ad85c900d606fc3ad455b8b8a01ac31b80a9094a14cc37792ef09ae012419084cd899a127695491530e261272266c763013637e403c8518893b497c174909f0ced0c8629984a50c6e1d6c16e8107285901ae035854b0ab215f42dd9297094a47b43e2905f208e089445a914b0b62077c1f54225893a467424d8067203a1b147ce832120e101b62a585bb23da1f14252870907d501ae05484a5252e19a42e482b30afa01ac112806d01522a3c31481a1158e10fc69683d3884a29f2112c669094a272c2e48637252e39fc0df87090e62089430085530a42145c08384cd0fa62b2a036c6690b9201b20cec20b276101b633484a51e424a5c25286690152) (ReplayFast.packedGroup 6 0x68420745518a9618dc25285330dde47b4a0984d709221a1c1d390dc80d701ac2a8860902a62c1c5e38629087e192447f889f0d1231640a986290c9223cc87a917107ba3192310c35508cd1826638855180d61544302d2df0c074dcc9e345518aa2189c2d886488aa301ac2a886110d62295a2a8c6270c9223cc87a844b097a1ecc2a885e5932236922d9c155005916c647f889f0a99165ea1786290c9223cc87a8b1d0adb45c4660455180d62faa2a4c5351d61103e3e287308643071c0e6847e80d716c4190803900d6054c55688db182d01ae2d88321007201aca2b915d0a922a82190c5b10642054c22086270c9223fc44f801f0aa207d45b54321864216c408081cf0ada14ec2d981f523be103c9e385968b67516ca2085968adb0c842d881010c7a1ff42b681f523be103c7ce93c713860be46b2456da8b65104014854918ad0c862d885b30a7615b408081cf0642270c2cb8721084210949308a6516f116ce2b685b1087a00a4313864911fe227c344801f196e07d45d443218a760404758924706d614ec39783a706161bac3c285c5064116c6638942f0c4e112c014864919f2167647990f112e101ae9c5806a8b2f270c6b2872105ee0be428c91331f5d0c6e14f831a88234e2c208456da8b6335c9e345518d1231622a6c33b08cd152619a8d648a5f10947c4451f8a92203223dc70308f514562a08ef089c71c0c20944cd85ba45a2257c42315ad127615d8d44892b04343e189ce881f187c31c840f01a626ea0fac63903ea125406980cd01f60b7411a44958c7207d4246884905ba03ec235431b8856080c1bd831a891b10d40c6821c88f70ce43a84321894a14ec08083211c0e019a035c48d00d6125401c848d187901ae246847b093a189c58e806b095d131647a84e311f101ae06086110c6e31c46978beb00d620d447c86450b4a16b467684a50a661bbc6d4941309ae019c0e38491067e0e9c75844af891a339224ec0391879125619b8c7080d701ac098448d86a600e424686110cea16dc47f868b1861123601c848d28b651046b2448d988e332c63c85b70bca4f1c1c393a306f6329a23dc039082211ec2398d9e88f700e4208841f1b3d11de5678723154d11ce2398c6f06a2302a239c345066e30ea235d0fd081626644dd441f86b2348c1a68c148823129494b85c525de14cc1e0917f0b8a422c7d243c18b8a1bbc33492ee877b1f3c3f1859e802b03b400a43a18f9e1f8c2ce405d854e01721c8c5ad15a5097e223825e871b1c8475842e584ce0ef216cc3e322c90b267fb86371af2493c1e385a2855701248a942618c22061212fc44b1545094e39186cc83231e4449f41738fd64f0a086c4a50b66129431b8eb10136439412940a990f202a202ec271021a017420e412180f24502086c38d04e61f1a04dc4a5112101b631b9169038e0cfa01cc03901364b742e2806c82132b942d68b9c81bb1994841909d050a42da036c0dd013601b412b40dd80720fa41f2809b085e01b41f081090c6e0374239840b094a048412a810d1a624c348f9940103a5048684f94512625043631b80390212026c1f283e9085e01b423984a52826102c1f08f9504aa34c4905819113624fac29782e681bb00e404d842f02e601b60368039085e0f841f2846b0fa61bb437491ed0c0a0372036c63700da00e404d83e107ca0fa47ca84a502424c348f98fb9021a266a090c03907c23e5425283e908d60f940368369021210bc0c893e1233e28a430281210592464c1d04191894a1374954899a80db00e431c845322d21954036854b032204f47dc80490aee1f2c8f641918c7245a40e3854b094a0cfc8f68493126101b601c83e11f2a18e42299169038e48ac1f289a50412026c217806d19ea1294a0983911b8226c4130848c80db00e41f283e10c72114c8b481c70caa026c217806c821b3a844de85970fcd01b631c8209094a0cfca0983911b8226c403684dd092a097a04dc5c50072026c22883e5054e10bc1f087cf23da18140c8409b807211dc086945108f601c41f4809a821b00e44d28639082211dc3fb842f094a0434a0983c100ea33d417282ab13620b64339915f23050f0608384a50fee10bc3e787e123da13741e0854b2552107a23bc03907d200e41f0847b27c211dc8cf87cf0e6111ee01c841107c23e5401744778caa00e220fc04f092a0b62208c47100710e862088d3100e60e82208d3e12416074c1d0cd47135625cc2fc43098ce60c221b9c60502410c8e1f087cf0ada3ab218ed0b10416433c3a290d484171d043a590d082b3082c0ac42d9a58a0ba20eac08903a90a363088b2284ff1fdc12bc6370b8a1bbc29984a50f061e14a09872f0615075679e81d513ea3cea12ac24d05d614bc38a42538df61ce20c7d1c500f23a92084c03907ca042401c92dd031d093617586af05c9063e01c83e100720fa4084818e833b01cc90b418f831e3fdc0ce819b8a96066a0cec4a50b8a18dc2cd91ed23e61f4c7dc89bd04f9063e1038039085e18e422989a5099245a49c589a1038e1714828818f094a0e820c8d1ed0243180c3c9841c8213048408440af80561dcc05741538c2231e208cc2a91209042601c83e903361f3c3f191ec81bb15443c98dc104bd02a62e38a28814f0f74660409d908e4dd2035c087094a17149774039807201ac23b809c8073)) (q (ReplayFast.packedGroup 6 0x4222cec8f311ea43d441b91711a2e0f8460c40e38e6614ec9c7814d029e010c07144c988a20a9c9b544778e062ea219cc92901924e6212bc3e11995047e1f28cb6821b10c406b895f261e414203cc44b21f1002603c8c790012043431b945b0c0a13249e3410d80f22c8c08f859d0c6e095c03c8009067216942d6810d049619bc67e84c90f550ce62258f530e46341a08fc59d04ae01e401c86650b5a04341258d06821b189c3228acf08ee2b2414f80290672047c076852101ce0432332c44b0c4e191c7a988f508ee1c8c41b8c4526e22e522cec6650c6e095c03c80090b3a16942d68ad10cde19cc2648cfe8b3b112c313859d0c8d19ce2398bec8cdf112c313881b1032148433746658012095c01c807915a2311c5cb87f7007207c607081f08937345c60e43c18a660f02244c6651095095e03c8c79001217fc12b92df04ae183c03c867284af112c00485ff0c6e122403c825717e62bb413d872312a23d4c44485a50b5a12945f6854b261a47b40d087b30f8a2f6488483e51799095e244807909362c8413d802912aa148442f889304ad126e24480791a0e1c8c36288c8891301e400485ff09362c042448bbe893700242ff8605001217fc03c8bf500121fdc29d836d00f2126c59186c58b5a19ce9b98cfe8a2b33448c1449b88964f347a980e70e4225a428c83e1226512263fb836d07c2317413fc1a51d3a05e6390895c80f305e4291852500f22b7c03c81790a4a2ab403c81790a4a1484308844b078211cc54781c9071901e60bc852300f2322403c848884af18a4224822f045a191c07381a10ce501e6004836d00f20acc0bc85210fee017e25285c50dde145402f943280f305e429285230a42184403c80391522296c54f844b08e60f0454d8a7f0b5a0e3203cc1790a461484308800904fe095c58285ff178a11341c6937300f1095e004836d04fe1fdc12b8c1684ff09fc244c1790a4614843088009089617fc59b8c07071a4dcc3634109871a4dcc084427f801205e429085ff06da1844225827f15f62eec2398d35071905e630886c509121b2c0bc80c119120d44381867511f2205c31b84a509361d420bcc48902f22ab2365c48902f200e460b44898d8a05e424480088d8f16b4687448980721844313802915be206c603863918ae0cde308864911f220d419b80c109111b160bc80390d8a2ab433a88f9106a305c6998b068d8b1844313844b0b3a1922334c0c128c105e636281790cd20022362c5c50c2219f447990f10c4e112c36546c183421a3a0bcc5c50d821844314864911e643c487a81790d8a1b1c57e84450d9714d40bf46c78c5245c42d6937318bd1b162e287c5160e16b45118c7e82f317140bc46c18c2218a432488f321ea11241df822d01ce06842e2868f8a6a4f2a339c5a5279519a62ff8bc68c7f18dc9f846018e2636ea2cccbd50dae2d2a287c70315f513163818bba81b743c487a86370a1e3694477860101b5126e39084c4891304b4073932088232ee44948b48855718a42f641798a6a412203cc5ad18f901ae291852514cd002600481790cd2110403c806b0a421714362862702fe25544ab8893113e25d43448cff0a9622a49b98bcc802b081c30f8da90d8205cc0e684ed0029002603c806b0a4205e4334863d07820aac3fe80090ce6367a112c423188d01e603c81790cd21824035844100cf118c44a90f10e7614842be84a508e61bbc2e284d700ce454c347849b0c7e05fa03cc63d08221ff471e8e3b02f219a436286090c6e01ac290857d094a411c2e2905f092a504c31f85ad0d8e36a42a580ed034201e42cc87c508b608948f98121227e22c47e5912903ce12241f58f39207e1ac44758491205e26245d546c799fa1dac639441180d6104429085c509291b163348b2286471f8c19140af8d1a02ba2c9c4450b2512d600984b48d5f060c3e442498d5e09222a8c6131b8d11ce2dd8550883f11cc08a841e84171d3410546c1840e3d3a35fc5a7147d1a8e22386a28d6f00e4093407580e201d2034c44700d11ac621f8d2c8d4706a44bc44118cd205e4080803906ea19cc208902e8d1710f421f8bbe8ce7107c58c466980d605e429085c50cd2110433986a30d1617142a884410c4e25c44aa89571126227c4ba854d17811a8e2e284410a422bcc345c62912e21c2c4aa80e727c519ce22085c50a46148424a80e7180e18a4117866f90be25540bf46698b8a14841e085230a4a148424a810100722aac54f8441095e189c44a8665a1e205fa322c039153118262128b968b73184c2128da088f310846d043f38c52253c42c88f511de4d446d28d8f0c8e1ecc39081a101ce11e2155c6390202303404d89bb038e034c1f94179894a01ac290857d163a17140bc85b90e761bbc977855109ae0aac347849b0b5a33b224dd0411b5e415c8fd849a8b7318f43fe905f0b5a14342918be326e63372286cbe926e61f420bccb1d00d614840bc83c18b8a129437792ef0aa214341e084d700ce23ac15586ad27f1168e22684a50c6e43d4878822f045a039c0d08eb121ca1c848a485a2871b356c7a980e70719143631c84a50b8a1bbc28b875d279505e631c81790a4218246338ce3157e189c13d895502021294449810d1d62145c4ba86d50a1a16e466e46098c7214842918ac5020212940868eb10a2e1b542e2850c881f) (q (ReplayFast.packedGroup 6 0x132666593d317e9095621184211839047e12a84eb00be132453a803916aa047c0048551226a2d022a8c629087e36e46d38b7d112a22743e290f5112619344ba81a10c7e2e3a264c05f09d6095400484c9226a184c01c8a890f1a2ec212ac10909d600e402f8009157e30cc5c2861326e220dc89a8be30c5209549be44eb80be2e5c19180090c4e109413fc90304fd132621286130c5210fc2a88da087ef16f444a432380be042467242758dae1b8208fc423084a2d52084c05f1646002489a805f17ea017c1fb811f1a0e2b4430185290211095629083f2823f00241fb805f09d62fd4228836107ca1b1c89887cf0fc610c41f0862704aa23cc4ba84c908a20d841f286c722621f842188cfd0a2a047c13a832289d7017c5fa80090206516c2758e9d119206842d2868e8993311c653824f06961cf21fbc00907ee14841b187330d9d126e1f0859c87ef002422887f706c644c4004805f16460f94a2d849b0af200e4313864911ea20dc1fb84c926fa2e5a264ca751a2e2ac224dc6270c9223cc47a90f5106e126c1f09171191a15545be449b9682345c5e643f789362d52034c703069e01a21c6c70319f10ce61a78bc281b70d8c372405f801244d402f406988462f0c1fb833880bf01a402f8af280d7023c0a7406980be184403480db071a01ac01c84c8871b0e34479800921e24d44275c72104fd036e034805f01b601ac27540db8c520e3447980db0b2f14842d140db871a23cc06d80088b0305bc0b1802c81b743c447787b308a20d849ff82a70c52036c89887e307c2095206dc0db15f50e3631486110b020022034c05f00d21b3401c8611071a13263148649163a23fc44f8a691b4e2bea034c05f001211441b1806907ca0f8401c86290c22002457d838d0c9223cc5868b13084e0a721c6c52514d101a600487f7099201a206dc6110c9223d4a258ae680bf036c02f838d0b2e148c2928a8c8b2f0e3402f8a8f0c22189c32488f9106a34cc02f803917750e462208484871b036c02f861109d614842918525089a4dcc1c8838c89d71844084c6291326192206dc05f0c22036c08480db00be00e447c8835151e14940e4cd331775036e02f86110c52036c32386490a4a002404181c881b718a402f8039001223cc47c88ff21ea20d444f917101b613ac29285e50b2e11044748c308bcb14941ee86990a1b34cc61e44eb958e457424f40db91e60d8c1f080da84ab43c487a8da51346068475640dba1e243d406d41098cfa1494547406986ca18dc399853b266e1e0c3c084eb0dd61c7202fc00900be042412a85e50c22199408186370a1a1b14290852319b6171413f84a50c4e1c84872806907de1e52362c7b3056d179612a805f0bca1b12126c43701ae0d7488c824d0e291b1647f889f0c42301a126c437054e035c126466f854e257a2f2c10900121676399856d86ca040c2ce410980be002408487c50cca143606586270cdd042647f889f04aa188412a88ff113e017c0848009004a301c5dd82b986ca11541038437054e035c88c824d0fd20c2c1778e8684ab1b5402fc05f0c22002431486cd0572095432386491266148466d9171034a111442d88890a1a36e41f783bb0f66179212ac2b90d9a18a40848611001223cc47f90f5113e45c466d85230ada2404a128c31086e035c1ae9119054e093407387150dee0ca431b857b04a915b615c805f0c5223cc87a856c857318a430880090572191c32485210dd117962d286e68573179421f86cd0c52042400488f311fe43d444f822f0d12039c15c83dd109a18846114699a3be4e8215cc455040e10dc15380d706ba0ae434c40c78586031c01645e58d9a18a402f86110e721f1447990f50bc9181629d87828b03192429086470b4a1226081870a8823000402e427188aa0d942c0938f04e20af2084c05f0012042430286cd0d8a1bb431386110c8e192449985a50a42104422084888ddb23d441b8b4b12522eea362d29122461be2302c6110c521994397843f0d8a24cc32386490aa21812362c43f0c5223cc47f90f5113e45c434483d50dda1b144808b508e5f18a4308872f0e7324cc28686468e5f2e34396c8f50df720dc4948c3c8ddb0f749d08423169d042636681090dda189c4998c068df32fa431389328ddb042437686b316951bb608486d580be2faa084c6cd00be002431486110daa24cc32386490a42143421f855102111ba62d287c50dcf040c4e746d58daa1b5a370c8ff17d6227c2208463084a2d2a36bc62911e623fc87a889f22e233041ea8b828aa310942a893a08dab3a0c47946cd8cca0022365c4231671017e004845106c2017c89887e30f9e040c29a89ce8d8f0d84153810c84ff040c2a4411f886229648d9847e80bf002402f8361023e2d2c313827e8cdf1844499872d0c8d09fe603893307ca23d44fb8bd4823f047c13f40db934615ec06d427f8c522ea449988f321ea0f848b88b82823f18a4228811f21ea4ffc8b882a707c219ba08fc6290c22212c4798d171266047a02fc00900be2d2c31383e517aa155441b88f512ea020c5fd405f8012017c13f459d8a764d5213fc7f706c20f8413f8b8280bf18a43fb83e506c2184436382a70b3a1924290805e8b3b23d4a25859c8d8f11449b546c591e643d48b88cda8ce71c8446e466f986217b466d466582061ccc2a446058a42) (ReplayFast.packedGroup 6 0x128a065ca4118a20ff46008205045a068c0f180cb08420d1c12793dd07f60e62065c7010e0a13c444687890a3d029e66b8d0a809b18446598441065e2e8a01ec6270c22192447f889f138a32ca00ac03d002a013433a88f9106a14942864015802a00f4563405d952e24a4539404d814e005401e804d158e01746388009024e16ac56382090cea23dc423808911ca06840f6405d8c22092c67c404d8012049c563867511e643c44768cc107ba00240938ac70cea23cc87888ed1982002430880cb086e081c22b805d054e0d7c02687e90e260c2c177911680bb002456386110196084422b8525086e18ec87e91692456041c0e282790ee6087447080450a6641542ab876f003901361af82a708ae10dc1038dd505ce1064068805d083a0c94085804c8423115c17f40a78012005401e81270c4e18442d5864711e643c44768ac7014e327434d8b8c84131844065c0cb024d07be3fb8f72807b005401e8208839323cc87888ed1579019e3de858e807b002412a8067039244d4093803d0b56149430881ef01820844644835111fa20e2108c5250c4e08920f7cc570052305a01ec5250c22189c2d5864711ee211c47c883508621fdc1f2940f20aa417c66887e50fbe1d943b887d52012419c83a907120da000c11e86970d761bc43da8671102634cc044803d03dd07263088009024e05cc31385ab0c8e0954292806711f220d40e4406780ce44d403382550a4a002409386110c4e16ac32388f321e223b42c583e10421095600481270b56189c308864711e643c447683e11579083627a85628413005410481790b56189c308864711ea08342928a7d106e24a4550420d802a0832112c63b066d0826104820d0a46149456f420d82f2189c2d586110c8623cc87888ed07c22af45c183e50419084666d802918c9083634d8c9284130da4217806708a64bea0bcc009024d031e608892916cd019e00481270c22189c2d5864711e643c4476817307c22f8202fc5ab27d9005602f80670c2200243138015018e05e41088523041a16ac32188f321e209ec4768208841b210429186270c2218f413d872312a6255440b889308f6190c61b8cd70419084666d8cf111da1ef44a081a912a2326c40a8a631b2a33aa0bcc6270c2205e429182110b5605cc3218bd7242623ca108cbe712b232f2063c01500ce00241fe861102f2032c2918627022a18445f38a0f089a24cc01483bf11e623d463590f511b23a0c6d28c3703461c0c1a583dd018e325a0bccbe902e633c200ac0670bfe189c308800907c205e449988f321ea43c400a817311da2f8200ac0091802189c00a41798c22336c2238d130b561ef4267405f82f2017c03385ff0b561894308864711e643c447683fd197e09ec104d13518b505e602f820900ce1844004862702f233c45c485230bda19240148c3711ea31ac1ae883708b203fc2b08bf7054e345c2fe83250422325a0bcc5ff00bf002431380670c22017c0b98beb0c2205cc2d5864711e623d4878883711da05e41128d1707ca2f220bcc6110b56191c47a883702e605e4291825482f32d2468b83d917a5017e313861100be05e46788be70bda148c4998029186e23cc63590f51d0645c465e405f8c4e0f8413a8bff00be24ca13ac61119aa06942d085231a2509562d586110c8623cc87888ed02e62f841ec8598849b1c849304233846a08a40a340dd88ae43f411985ef04e902ae6bc80dc80cf1844004806701560d940868627049a16ac32388f321e2095407f856117ee17bc13a827f91da330213ac3f90046071423f88f1028e011410f4255821a1844065424d99e604361b287548157019c30880090156189c0868cf30b56191c47990f111da047e1fe8cc0821b184467980cb82e62faa055c00906da1fdca0783e103ae3f943fb836d226210e4055836d0fee0f94898840b021a10c41f081e51e721bbc6d185148157184482f8f530fca1c84302406b81fa01aa033c00900ce02ac24d8b8c8157126c0558cf30e5a28d2055cef7015633cc51a88f311ea43d441b891d252102ae6798a3511e609d474180ca80cf18440048067023e17fc5c48b610b5602ac3de83fd16f5047e308811f02f108960b988ed167905e65c48173167d047e08f8611169605ce2268ce8823f1fdc1b68b4512ba1c8474e81a507c22e02033c00900ce0ff4308811f146a23cc47a90f1106e23b468b892919821fdc1f285691831047e00480670bfe33ca033c067146a23cc87a90f1123a23b45f080cb87c22faa033ccf318021fdc1b68067019503b64948c508197253c0bc935080cf184416f405f980223cc87a8015a2e23352004c05f1646017c1918441049a00e41128009002a4f1c3138da10b5a2b242408cfc802b017c08f832300ce093401c800905721c6c103861f019603b40b980150fa61a1c24380011b110026004928d00be093401c8323044a1324033c067021218f43fe824d00720c8c084805f06f211f48174067864609fc02f83dd0882189c9e3824d007209542318067081909fe0418008849b017c19180090af2093415c83dd04aa189c13f42b9844a1322126c0090af2002408f832300be0ae41268ccb17ea341c31483550065093615380d7086e0d74175824d0dee19bc000820708aa0c9c49642b98572332c5fa84c90c5245c421090f5194e23cc9d1897519fd)))) (q (q (ReplayFast.packedGroup 6 0x12e59a853d00950ae62b793e681c70d9407142ad866a0dec1c342799b264cca13ac0c10e0621d42ef892a84af18648bd42258a7204040a6404b966a08943fc8257135e18cc13a92bd25b6454402592d7127509d64d78a69166e095c57d8b230182143c38d852701c214c47be4257935e29a459b8b2325ba2c1c12b8af3096e277c1f28ae701ce2c3405f84051066358a12bc3450a4e18bc07586ab09f62b9c05892bc844b089412c8b34844b089459b8b23163a2b9c59a8441084a1cac534833915f6095c57992d127162c1c12a8b3084af1104317876b160e3a0c44a932c84ab18ac3b5423b9b4a16cc6c742259646089459b8b1d14d22b9c220872a844b089459b8b1d15ce2cd421292d1160e1dac3158b310b8214e408092d1092908965918af3044a113459b8b1d14d21cac5734225844a2bca119cb31045b45cc58942259626045459b8b1d15ce263431784250ad61dac06283550d621ebc0d5802c82e74a6467f40ed8352069c5ec40df891a03ea06ec0dd16de05b45c740dd82d205ac64f405f8a522a22014c0150052189c004805f01ba17846838d030b56037ca178173278e516c01186ff28ad037e06e93c728b621bc02f40dd80be005401480091a0603b447990f11a0e09ec89a8c7880bf00540148627001208b42f092df1a0e340c0d3891d0b563a7442d90f50e421c8c40a88f318f2163432584990a4214a428c810328ad00a600480150052340c2d593c70bc2177c119805f17ea037467280df194e0f740b9cccb00cf23b40d4806681bf002400a8d030b5627142108941113222743ca8ccb108e224c39084570046192c29086ef0ba218ec10888a301be489a06ec029002a08cc2f093c700be21bc5fa405f8012005468185ab034e247422690f50bd222543de8ccb07ba329c4e28ce50fee002400a8d030b56329c02f845307c2200c6658ad103521a8c88786c880bf0054004805f1a0500a60b98233002a0024112822d1a0616ac07689f111fe1ef444f8ccb0052005c56840298052037462384af18f108b600a8009045a340a112c015044a03b447f889f138a329a0b9c233047600540048d0301da23cc87888ed02e632541f08c8c82e703b447990f111da05cc12a8cb917b210c42c587f719a2507c614425587c23392119c233002a00245cb8d030b561b42119c0150466089400a8ce5002a2e5c6538555109622143518256847b0ab4015423b802a08ce1f28ce4845b05cc5fa42258012005468142098842117a010c04b004107ae2918cf883930ccc96c418586664dba07bc1a90f7a365206ec0ff06ca0372011c3f9004603dc18888af057a1004069847f03964c5a082c24f04ce3fca02fc5ab07c2075c0c2884500be0584944861f020a1ef40d480030faa3f6a082cc9302da333a02fc5ab00be04140f541a3849e3d7a014c43701ae0dac014848d043a29940be85ef01f608ca0c2d0f5110a24745f086a317a9059e42f89550fe5042e1a1834115bd04160d48be081db189453040cb8846031e291834f1c45029e20f8e92807b148c01e85ec809b1bec5c6403d8e064ba2014c0d7086e4864137821d07f217d40be868d0709005600a80a7007a184402685ab115a00a41ee81c880530054308804d0b5622b447f889f088200a4063884d0c2216ac4f887bd1861031e00a804d0c2216ac45688ff113e11044268029009a18440b983fd17750136014803d002a002456c8167018e0134076889d1126298c06540ed8882041408580250c4e313c616893311e644d487a91711769013606384350882189c30880ed112a227487a90f111261fc4456864912ea1c8429081a3030a0cd466a870f006601346004185985a31248b8804d176903b60128c50818f189c1048897113a20dc4498933030a08242208627112a43c43f88721112e20dc076856d018d08260128c2d0a5e2d620c2cba11252313a085cc11090a3202082c611095e061462740ed820a225c41b80ed174504162578c508197189c3088224805300f400a8611001204140b38029024e16ac4f887bd157900a62208611019616ac0b989f1115a3d4c3de88ff0e42227c0858cdb0a4600a45f0850718c9032e31386110196035c2a78209113a224c112c8ad1266242a104c4410c223354689870f13fe438429180291ea630041988c830e42141a065c6270196227444989331a25059e1ee803c82170cc42334105807a00543088009021616ac4f887bd07ba2af430885ab13e21ef40b9836b0412059c632810517c1082630885ab115a23fc44f84411ea61c840b9854d003e2dac2838b4a82cf18442d888ac8217184456c83dd0216059c44a84410c4e43c43f88721034715b464141678196035c2a78cd50e1e320c4ff81051801042e308836b0566189c2a6889511362274878887111260c64456864912ea042c06b854f0e1d042e308852105e20e4c19d8cd517461c3c3db82670e0e1eb41dc81e702ce42843d082948197007c5d1403d802a00f4053c67f0ce901361fe810124da46cc6b6403d802a1844004803d0b5622b447f889f088208ec00a8611001200f42d588ad11fe227c4e289f10f7a05cc5ea83fd192500f656c8cb3007a148402684410c4e184421089c50f2a368444a8897113a1c842d285ad21ea43c446c888106321b0c0538d0b0c3e032c66a91711802040431d89bb019a) (ReplayFast.packedGroup 6 0x2c8c211834f087e148c8b745c780522bca2d6c0290012171c2d646038052002459845f98dba167a11ec23d246517a621586130425091e85c82472189179e1c991350bc117963098ae68bc300a426c85e122e60f7458945e18052177e15b8af28b8f45cc58745b384c2301a26cc4d90b660f9c00a8b308b67136468145b19a422e8a2d6c029163d16ae44e88930cea2a3a026c611009a0fca2d0c5c901f11666224866a8b2f0a7c199933e8b1f02940154463a2da118c365458d8c26183c5a144ed9a7a4ea202fc6491266017a26cc3e7001103e62a58637094a14d404c84d9092602a427680f90a2d147e28f8c588b13266c3f086bc8af31bbc13e456f868e118a2b6c89507a9155631490f50c9a08bc6a78707035615522b4c5971129155601b802c86eb029c1ba449d98c6240460442b78aaa0fa424e82b71939155624e85508947099c251427b84f623b465f44b582fe049a24ec3e7093909fe47990f104fd127615b802907ca2c7219bc24b166d0ade19b8c59056e155419b849d0ad22de4241c1010c761a7460683ff036a06ec23f84b508d6120a2b4cc03190a1094313876b196213d4648449d8aaa0cdc15b856908ba04046428c03181a14ec0da81bb0716127423f91e116e613d45b64569856e15543098425087a14ec1c580b122f620dc44b82fe87171a742058c0d10424c941c54555866e15460148b0c8a9f2c1c0b58c7e866f0cdc28fc3e70a2b00a4583450f88460cd49b7441784f6336c4768ba0866f0f9c15b841700520cda20bc2b7084a00240148b3107fa13d4589433795ce07d45318b2b16620ff46068b13066e068420b450d80522b9a283c029164513cea278b8f09e62d5a27dc7bd082f23b4964841689eb0cec12844f38a4a236a278c6130f190ade15b84f118b22ab427987c116d60d4c2208ecf18f113ce5568c17069a11049d7889d112619d463c44f1856e13d435b84f1156613cc98888f32426324a27ac4f509e22aca27bc8ed157113d6278845d23c219dc44e889309e719d465344f187ce0ada1bac37517b913be3138341087a108c25788db22da225429285a7099b43c44768cc2856f00a458683dd14d22c8c004828d0a4a0cdc15b44cb87ba2aca231c6131b950f1e21f892687070dec2219411110d0c062a093d0852f024c0fd84ca84d70f8c66c423584d60c0435d829680f70e0c03d836718a901ee65a838300f60d7462a407b80f60cc467b83c707fa1104210939d112a3454643823519b10f1e68a8cf7180a35dc643438380f60e0c238839487070acca05871b07061ff40ef83eb078e425c1278cb4878f4b0495f8fab1fa2436c7ab81e105163fc41e390ac80f70dac03d8fab028a32d462a824f1ff604fc2318d05200213f47af446380f605141b58cb518aa04e43ac8fab049e1524002407b8dde0d941b5807b08c615041e392bb249e35e41d78cb518aa093c26f87e30fbe423484d8fe9099a4262231c36500f635e41b683eb04fb1504565407b80f60dac13e826323ba14eca3684630ef509f61b5836d06ca32d403d827d09de1de465a8c55049e3fec68284fd09e1118e23184da80f70d941b587590ee2219c2798d7922be01ec28c44f386d64d044cd44f1884e093c67b8c87095e35840c244efa76a13ba275cfc31f6a079479144cd8f0e1622047c095011e00aa07bc0f725921fca114c22918190f36954801c8653040c1e68328865f186419744c98132307a1c5c09308290596215829f095e22541d986170856225444b90f5106e363c6d2917b0426018c06180b702c903de31580f681c7115408180e282f70e2c0bd93168947428c9b090c4803f1e8c00f449b89f2407a24ad1dd1f56051a246cdb722024d4a23ec079129d11ee2908148883f10ac9ac416582ca179a1d8c29f095e35849ee42bf8fa6137a062c2b90126031210bc335084a080c41b82bf042d0e0e67b8383282e34541c1804b0762107c1aa8c05174e10941fe8c8519b20944688441f94ca10dc40280d70be608740bb8c0501ae03ec42481bb015d0e0e1c18d150ffa107c1ae8355205d107e3fe940c8707012c68a862f07620e0c41e8441190e32d49a98413a1d2044a1fdc0fd00550ec63fe871b2816107a1c1cba7084a1dac643430387860fbc12840618af617e42e4863700c2252a17ec53511710bee27984f708250ae634e8c0d081606d40dd841505764c9211ac88510f643c43918d2904ce0ec4311830307f6039c1db81a104690946220886a8117081404540c5981a04040da81bb01730aec0a3408b884a110400f8897097611ea018c4250571003619d84250c5e110423282eb112a225c44d8257143e43d48788871017203146d2822f26a223bc0aa806300621c9c39282fb05fa194c006881f10120ecc3c5880d07060944045829488f718bc21286190882007c6a786b10e0e2254062815521ea00b411744638a2605220a1c13502864982217c2a9005603f41df441f86e20d54860406b8a6a01aa206c34f10a220dc43b889711764f621dfc5350e190aa61549324870f171c34742438482090c44543858a6212943318f4280b7187402d43518fea197a1a2c0c910e90ce631c84cc866f2c4c3de8b3082cf059c6af432788661d4a191cdbd112a0c4621e82ff8676117a175c441109620dc35a8d7485bf11040ad42bd886a350c0be847f0445)) (q (ReplayFast.packedGroup 6 0x309212bc64711ea20dc4948ca6848f17ec5bc417f8022061ca2785a5002205fc12382538c4e2fb432388ff10aa24a45d942478b4a05d60ba93e683df02641cd41bb80222d2a0c4c011030f17ec5ea417f8022118c59c40ff84a617e203cc43f0c5211e202bcb3f27ce2f92008c01100f205fc09381bf1b510046008817f00f24db411084010dfa101c1ff81870c3e276c0dd863b226a0e2487e804f0baa36743ee87a50f521f643e590eb06de0e9c12385090f05004603c817f0bf6038412b81ef05ca14945aa8c1d0c760c6c13b84530dc648ac0088189012e124c07f8056863713dc1f18c2885cb0fa42fd807915262a5c27b83e3152907be12b807901c206ec172831b017a4e2429284f1109607bc87883e30bcd0c6e1f482e500f20c6c494884b21e223b41f18abc863701e42fd8ab1157e13dc1f18ab685cb01e4070817f05ca1b8c2e98189012e124c02b8af90aed0b9612b85fb063614945b78b8509ee0f8c5be425787d20b9412b861300f217ec61284291542215c13b43758d2a1922172cb5d04af0fa4312837526fa184c03c85fb04ae192447a88ff106e227c172805c84af4df43098ab1155e03249bd825686eb0fa418d945b11b62e3218dc07914f909fe13f8ac685cb109c24f427f89ee2af213bc5fb18661a6c60d42178a52184c2128864837744d403c83e90c7a0dd207fc2cf15f2367203cc07907c6085c03c80ff04fe189c0dd827684ff0f8c6428c2c84ef0b9407fc3e300f230c403c80ff0c4a0f8c0dd821787d233020ddc61307c6110489a82b718ca0cd42579453112e148410b80b1071503fe0bf857307c62e0a03cc27f00f209dc07f843918a103fe0bf8573190a2d6203cc27f0c4e19c4223817f0baa0c6c10180ff226a06ec03c894f0fde1ecc9f288e68377321464140ff8c26080c223862708720ab46a7815b0d6602c463a864901fe06ec23d431b84fe0b960bf8573190a2e8a13fc8ed0ce20dec4a888890f7a111c60681a1077509de62889a51879097e210825082ff0fa413f82e502fe097c13b812684bf097c89a8c7f0bf64c4418d8c351856477c1a0825086374f1c2778cec84ff097c1728ad484bf0b9489a825f024e05fc13bd385037e172448680138026060c2b3827684bf4c4415b825f063609fc29283e919c909fe15b831b0b4e189c307864307d209fa12fd31104be2ab45508abd09f623b40d0895324da21f407385968637169c313860f0bf611048ef84f722da0d3461842e5890605fe20b82e508fa269489a82b70636189c34d84cd186a31a49c4937d26fe112c425852102fd13362788c3e82ff43c42d2817e86370b9489a82b708fa2694101841706362aa454d8ac1055a0f8c55c447d85ca105c18d9135056e11f409393110d3631349c484cd109511f689a82b705ca080c20b831b15522b6423e8a9a89e70f8c61542e5882e0c6c53b82e5134a13cc5c342e5882e189c2fd8b711732143c5c38453226a2d9431d931122d22dfc0d0837b0f7a0b92287c417173217ec5b884f707c62dfa20bc31b0c1e105c313867127ce212c41b90f111ea1afc4d386490b4a148489a8127134a06fc252817f0b3e1f144dc4417a622105c28789a51719143e307831b0c4e1a3432388f321e2049c4768b82882f18ec8838627226a0adc220842108ba0c6c2878b5308ca22548788417024e183c23c916f0b4a14840bf450f8882105c09384210c1e29c453786270ed6245423c8a7b112a1694878892e882f183c31285a708f10c6e1fe8417226a0c6c2ff8c850a1d10e63139383087210240df93850c261c1c2dc81610b4a4d7c2d881fe8a1f080c15b850f199a312463d82ad19cd143e101850f09ee30ac62f8d21198513de47690e91229105e89a82b706360ff45bf8417190a2e6220bc8ed12ae227c48a84f68637183c89a82b7082e4f9c2148837112e127c18d45b1812603ea20bc5ff226a183c64283fd082e2e245b38b590b622e42287d13507fa31a465d8687230113de2ff8b86865b0cd4128431b8bfe17ec19684f7226a1a7464283fd0872337c61b8c6b063632f227bc2b71cfe325a196c2030c4a169c2a3867102e20ff460681a109f632e461386151096213c41b888f11a223d41968642882f19c431285a702021a7460684390342105c43988f30c8614841c580b109f62d445af8b7b049e143a20bc57d21e2234c4768985132e2d7c3908499118e105a23ed311157211f427b468d8b4e049a343cc3500f232ea33fcc070a462fd233ec8f321e223b45894671a26a0ada337c4af1ac2143a334ccf303623302332d0f10cbf2f844768c008ca71afc5fd4645a2e633022aac629133a1922244c6290c92148449984890c8909064948175906e23d451941558a461b6a079c6130b2a10fc2aa82410765030e2ca8613087e18a41a784851ad6225444b90f5106e19341178f3f00c6055406180b702ea03cc415883a88c70d1c313844108c5192e211834723b518fe5c4827d8dde0264252827c8c47337c2d38cdc8bf70f9c11945f99b4a00b46c745af94e610fc42645618cd250ec5d8445983621ac21e7c57b240e1b4c26f423d8af617e490341bb97ee06ec0da85610bf60f3c07f8459012610542d7823c8bcf23b465c405d80ba2afa119c0090bce00a457983dd046502b605688ac8c0b00a43018625051a2cdc5798afb163a) (q (ReplayFast.packedGroup 6 0x2ebc54b8c33183618a429283748197004400580b7018603842fd8beb0c522b1c05e937d1eb21494a1f8c95012e096c0d140c3971a02de00885fb016e030c2ca84f117621a6c5d640c3816e184c00580c30c5201a432385a50aaa032c56c40c38022002c54740b78016004406180e101e617ec05b8b4f123e2d5205bd45b016d03ce5a08b390ac214941a68f731ec63da41628779169102de6d3889521ea1934878834d084610fc3148e2322da14842d280b70631030e0058a7c816f161c25a406991fe227c1ea403d987a1754309862719ca24a4425883721ea43c42de88f51b4a23bc323858711cd002e01e800b013214ec2fd86ef06023bac13184a70952457c4cd404da84a388c17c89c2807b002c1b281ee805b0684358400b801633e4016800b007a30f431485ed19c900f60058b8c805b00445f5800b807a315c005804d00d200b401e8ba90bf6169405b8c771252212c87a90f10b7a193418c8587190102de69080b7194900f60168069009a002c01e80f3013214d40618c4681e7002c0268069005a00f4309834f1202229444b883722f602c429083a6807b18a42fd803d169e2d34210876a807b240444a84230c52169401e876b0b7a2d9a01ec901112a43d432690f10b0e0c62016c069009a1694005802d007a03cc07c8c4f07ee0f5207cc59307c630ba079c0f30b4a03e416f8d0081971094065403d975200b6034804d001600f42ac802d0c26169408a80f318a2265424440f3884a18a4065c6b10b0e007a061c6130c52148c49988a511ea0cc4065402d884a184c178843f0c52081408a81df01860d3c4808d6b112a225c0b7816321ea20dc326822f22f612ec016403d8c5217ec0798b55169e00f449940f38c52240444e889312662e5a034c011180e06ec0348078819720dc8da814a80d301a40088bf480f300445dd404d8016516c02686290c8e23fc44f83d500f2032a026c011037601345dc824117e501360088bbb037600440348025113a224c41285a117dd00f621f88ff113e044a005c00b19da0554005815b0c52156c2fd85a7007a03cc41b88f50c921484672804d19e505962d18c96807b05542d3800b0c7e00f20aac00b19da002c0ad86290ab605520adc01117d5055632388f5106e17ec5c693e7193900f6005801102aa00f45f28b8719d630d41558cdc807b156c2fd85a7171a03cc4258851106e230447a803d0c521924290815b07e633c20adc5210c5224cc2d18622807b2ebc5f48be3019200f20aac00b0ab600442fd81550c52191c47a883702b62e1c12b8c3482b7002c2ad801102aa18a432388f5106e17ec5c680f384ae0c6a077d0f521e21f5c6d240578c2a392420f400b822a077c0ba820500ae056c00582e501de27640798c0f001a30fa079c0ef05e203cc27940ef8c2605c4383400b82b6002c1c48165016f094c2128613087e18a410284af066a0bac44a8d6b042a43d4878824302de058c05b864d045e1fbc2c380ef0a06458a0b2c165048d094e10282ad01e5091e07981b387c6333a079c425122a03cc44a4165887e101a005c15b0bf632b40ef85fb0366169c359800b1a4227cc0b2400b8c2618a4324873b0a3e0d9400580c90ad5002e29084250c2604540ef800b109608540588dce8017109487a80f3001506ce21f86290add056ea27815b16ae06cc2d3827d16b106ce2fd8079169d056e5cf82470846513c21f8629040a077c0d984af066a0a7c44a91db21ea43c42d3864d045e018c15687f10fde056c445872704a50a8619a866f09fa0ec20d9c1b321ea062a0d9c18b0c9a18a421f822f048e108c39d811503be062435f90f100c608143f887ef0d8606cc445815b0766094e1bf884283670a84151865083172254012400b887e18a4326800b045d056e10283b311160df40d9405782ea015ca27818b04a6056c1cd8c4b27ce212c41b90f511ea193435f81a10d1e313a1cdc4250c5204541cd8c3f13b224cc29188f311ea509435090f5106e105c326439b887e05c41aa8d6a82b7015c0ba944f031610fc1cd844702b633f2223c43f0316513c129840782e20d1c6b5439b84a6109421f8629022a2404034834f112a225c4528d6b21ea20dc290817102de058c326822f042a2874058840684a710942fd839b183a308c29182531c450e6e31485fb0736191c65b890100d2225464f90f50b4e19343608ca08317513c065842103162d545ad852308730d54711418ba89e032c03c862903121924290818b173a169c3858ba0831718a44808933112a48f487a818b0d1d032e2fd8b7716de032c5a744178426160410a4407805a0bc41d3c09906e2052a005c0630a5a2314415883f00150e6e21f85fb11fe227c12993ae871310fc31485b884a70d1c1aa8c22831323fc0c3c89f004905d60088389037605d4008818717660b7c5f64187831200445dd93e7106e225c2d384af178e1ccc2a48c0082eb16340c3817504a50e261c4801117762fd40348c06871300442c68b3916922d041a785230b6d05fe41b88970049015e00885fb0b4a513c0bf838900ae18a432388f5106e0dba02bc5a51796015c41b88f50b9220945f3438982fe2e321b7c257186a0c6e9f38c1a84af24a42f48cdd02e232520aacb3f175e2f8c0aa8be882ff05fc12b843f289e18a42d2847884af1694a2786290bf6091c12b82e58bf6) (ReplayFast.packedGroup 6 0x18a410f8613022a192403490cd11e603bc131404d8016033c04c804d0af2124c24884a709520c54167802b0f4a0e3c3d991ef1ee9030e13d8cf080d318a4309864911e643d42de8da50c52184c32488f5106e23cc87893531a96147c4f38c6b0b0e064c45f81ad02de031a006c0ab001a002c1ae8103043e184c04c8535029602c48bd884b21e23a0c9df9354801b02ac061821f001a10943148d070ed631e2006c0ab00d2148c08a821f0186080c0ef8c89149e0032061c0690a42002c1b580c280d3087c314861300d21922061c43f043e1094314861327be42446a740ab81862fac10f80ab0662002c1b580c30cfe20c2061c22f001502ae055800b018a2faa055c0ab0c4e087c3098099020614d40a580b122f620dc47a800b04a603140c340ab801603145f5821f0016031406180ab178e19fc6038bfb087a09dc1a186251ad613640b88bd48157002c0628099009a17743778579255212943d380aa8187002c06280c3178e16cc5fa40c3843e109400580cf178e0264026857908e6124c2548c010056030c27a8be084ef10943098757180d098e67585a119e1096e15c80d50715095e313861311bd09062108310843f09041f4800b06d6031429d8253013201340f784c9043e177437784df094e144c3bf82e305a21a0c185917d0186116a129c53b06d60a9c399810326d611549aa4147828e05dc06783fa84830fa412042478aa602a2120c2410016035c21b821d02ee2014217800a84832e345d482210482516c1238523172d091e21084388483002c5a5822f82020ae406a83be84430f9c5bc421f899201ac15d41c38686097a0ddc4291105019e31580668003000416941b78a72437a0c4c28d009505fe1c985e0819f033c154402983be00a20aac44305e504c62ee878e81ff071c4db40c78c52184c32388f321ea03fa016cb4b0d362fd2012cc9322e632ca005c3e9001630f401680250c22002c00885fb17d62b1c31485250c9223d447c88d9106a030464e824f069204c416185dd010e0e34377853302aa3fea016c0c704fa00b2063c00b00222fac679805d87c61912026c6ef060100b6012800b0e3618f41c687fd20d90096672800b809a0094314800b0bf6477c623861105ca017409385c9005a031c324852503a22a52016c611087e18a448a86b1112a22740d090f5112608bc016864882f722549d040c78bf6477c0bf8024809b0094314800b018e01340bd83e3013217ec0c485410dde3bac9e884ad0956098c903899a8313315c618852b126505fe47f889f274105ee2fd800b1849031e0058c5100bb17ec8ef80250c52002c22c83e3186101360058c46804b00445dd800b80ba002c21f86290c2201342e48025112a227487a88930c9a08bc32481a1005b039c6e4400b8016017400885ab0049002e026800b084618a40168629068e11bc07383868017013400585c9013214d425282bf0e61002e2fd8011009a002c5ea81a1038606e40e0847f0b922f841bd843b084605ec1a38461112a225c442888107760e643d9816110da087a051c4b10779017602680a300ba00445fa8ad11b4e225487a864d034236a2051d3c700ba00440268bf50c522b4446d85691b4d0176026827d009a00445fa805d0b9218a429a870b0b4612940818895139612bc48a849c80bb17ec653404d809a004408a812700ba369c44a90f51abe108c1a68cef07c6332a02ec44111d22274449867517e9013602e804d001608841ff84230bf60f8c0518205018e23340bf8cb319aa2454156889519060d9414e417f88460902063c0a300160f8c2ea822108060ffc06381890c2205fa0c4d17303764dac632417fa2e6332a063c4230bf618f43fe871b20be41b4285817f0312184406341899b06336a0bfd17301de332444a8900814700440bf404d8c4e17ec0c481b70146340c9e38423196606cc641804d049e0a820d9c365020607ba051d3c70e76108c051917300c606ca0ddc43f084612bc0dd866a80c710fc10286bf0a8e169c479888f0cd60fc47a989f1058e139427380630d861942051d3c70e76108c67f843f040a1afc2a385a711e6223c2cc83f11ea627c405186c302b506de0c4862708464f1c0db82419a06031c68941b7a78e108c0db80c71a1e169c32541b7836e191c35f8cfd120206ee0778894836f23cc077864a831300440c481a38ca630020c3c67f0c9105fe1f1865f030e255a0bdc24f17a905d61f1866882b71bcc394881d124904b61f18cda816f116455e405d80ba049a03cc97b112901762fd8ab3007b0f8c13f400b8016039c03c80b7007a00445f5861302b60174096827682b74fa4425412da6e2017201ec00b01ce01e405b810302b600f431485fb025a0dba0adc01100f22faa096c84b18e243d472a40f98a3e4f9c63440f38c221aa205bcb8d00f302dc03c862901e6002a03cc01100f202dc00580e70bf603e45d88bad14fe02fc6b1852510a220d4847812c81f3004405b80790c2605fc9b88a6a80f302dc00580f900f1055613184e081f318a4079c0e7087e08bc87a856c80f301e400880b70016040c5e38d2117e9030e0db817a816f002c07385fb016e06ec314843f045e43d444a80c314da2d3c065c4211231030e6d385ae816f002c0dd862901ce10fc11790f5112a040c5ae84af16d5002e00885fb001602dc06186130196))))) (q (q (q (ReplayFast.packedGroup 6 0xe4220800f002a2bec474889d112619d45914039801e0f8458e402d801200e4008c00f166e003c00880150a52180c31381890cfa1922008c00f0312005411983e1163a15440168b36801f0054008805f0012002c007800d25be01a4037852517e901be22084bd0f7a2f82034c0690012002c00783db17a901a602f800d0012002c00792df09ee2f8400480390186259202fc0090016003c1f48bea8023003400a805f0c2245cc6658015089a017c308800900160a9c103845500d201bc1af801127fe22540658ca680df017c2268611001a341c294806f01960f74653406f912a2274077933880d30f7c00a942f00bf00348b9805f00d202ac03783e7192502ae02f800d22e61494665406f801a45cc312864911e603bc0568cca80d3017c00683e90c89017e0058009007200348b9862500be0f8c66d85290c9223cc07786fe80bf00348b9800b00120f8c66d85290a22191201cc437040e2894399835f054e11543f4806904e6104418582e6802b013453480090016003c547800d22e60fa40bd80090016003c0068ac7084218941f180b680230d7c193400d8016003435b40098072002400a82b700221a6c63c4011802200245b54039809a00e2008c029002100e60048aac805b189c0c34011801200540a58b06801300a4016805f022a00540088039056e01bc004812701561a6c3fb811501e607c457a40f38fee0da41f08b0f067a1ef425140ab805a00e4573406f805a017c01c85e5066d017e00880150bfe29a4016c3e90023005415b801100be062c44e88930cea00b4591405f963a00b60088039022a002c35b844b0c4e005415b805f08420d040c58895112e2274878883711261fc43f786750e4a516c016916d0b0e160c2bf8b97040635ac45f9391048605bc0b180b302360494274880704d201ba02fc015056e2e3434d8ce4807300e400a80ab0296045402f8127164619d41f0867c815700e400a814b056e06243138b1d16461494016405f934a042201cc0150c7601340088453264245a4915810714d206d4015835b0015004600a804d00721adc0088a688073005415b804d04fe4c44534402d887a19e200ac04d002a2f1c02f817f00720054547802d17a9017e01c8015151e2d2c5fa869b07ce2f5201cc0150b8e017c00a800b0d6e112c01c89db25be2fd45f58525068212f412287bd17aa0f745f04039801600e40d188f321e20f8c32f405f951e005602f80ab002a0594055801501e6141a00ac0150157017c00586b70156054c8b98b6b18ca16541f08c7082a702ac00586b700be03cc8b98ccb172e0f842ca8ce481572ab402f896100161adc224917314fa2af41f08ac7084a1664077889505fd017e02f80ab0a2a056c0a989db0a3e31e44c58c7082b7002c35b917307c62a8a055c15b00be02ac4ed83e1032603cc2d6419381560f8402f89db005245cc52e40ab805202ac53480f3164502ae05580f301d645cc0c983410f5d064e1f18cb88157515c5639173015605ee2658abc82b70024093405f80be05ec0148009024e064c583873b07d231fc28f815b0b4e02b463841938012049c9e380f31c0a169c67f417b955a00541f48ad50012049c8b985a702f60f6c55e417b938e2b1c2cc842115650596014851f16021a6c570405f80be0594603405f80be189c0bd816503264b7c12541938052147c5748bbf0c221a6c0c38b3b13b62ef202fc62702ca25bc02f88f321e234a45e341878882061a0c5c4210ced05ee0b28a8e82b7113431482050c1e169c2a384cf1ab63d4c48787b901d2056a0b2c16502f631e4004812700522c1c33a88f301de45cc28f80ad18e20f7c63240ad8c2210840564187884212020bdc0f31ef2341a0b2caad15be09845684155956616545bc40b7816e2a3a0a5c0e3001500260048039001503e65c18d631995038e07c81770d5e038c00c877281f320141ce8409086e08743af846881c718ec0c181770d5e0cfc2354013a70a24340df8012818f0724428409d813a213a00acad1002a29a2061c5290a4a2fca034c35f1259018e199826720f1009e6af81b1040a1084013837b02a90136006860300c60f84026800d005208b2031c00d00522c740068029164600341198029161a018c006802900d201341138603045a1814210804d1d0605ea031c00d005208cc586800d00520024598800d005201a40269173018e038c589804d0c521084006802903121cec08a806301f2030c0c540f988aa4dac1578733020614ec3208365276e14649308af7090e09c42ba40e3818e01340348029001a038c11640c784a601a2061c0ef015901a60068029163a00340048029166200340148233161a00340148189009a01a4055c4210b3203bc44a824080d3003428a404d80d244d400680290bbe00a40048c0d07fa06840264069801a171a026cb131b322cc2006c3e900160134129800d018e087c055804d00160d7404c81030a6a052c05882a704ae1154055800d0c52087c309864907ce18a430988f311ea20dc45f8c8b22e60592026c04d001a02ac314821f0c2601a41f180c3030d01a60268099001a02ac314821f0c2615e425283e300d2256c32340c391e623d4878897b106e4d4407c87230185061e063864880d323cc87a944c809b0034055804d00d2031e0f58ce480d318f4055804d0ffa156429a85dd001a) (ReplayFast.packedGroup 6 0x14fc0aa8f42814f002467b85d719e600240a98cf919ee029c5f5811912aa424c9a8810718e1029e00480a7163a054c67c8cf70a7e18d4968871f18e233b439180f7023d029e004815319f233dc29f85d9026e19842f8861d171a03cc5f592d118e204c4679838b01de02c461e8735014e18ac43a40f3801233dc2ec813701e6055467940f3801233dc29f85d902a633e409b811912aa4d4c9a880f318e1055600485f119ee14fc04d85bf145247b4073810103421ecc2f58bea82a7002429e8cf68297186405f89ac826f00248f88cf68233217c08c891d16390466004811919da151c67b853f11ae217c31585d9026e08ac07383e319821ef42c8849910a504de2be81748233002497a8cf6822710941e3410b8012321a084c0091a29031630e8d4280530044013c009004e00a403d8cb51a222e9c08480091a2218ac210873b018a44d4682940b18aa0d146434109980a0f8c037c009196a360c66c4057801232bc5e89173191d009e0048057040600a403d802707c632d46888cd90f7a30340629135034231541c18c86804f002465a8d11180a34540d98c87004e09aa02bc009174e00a6014806f0212015c1a788d480af108c9b2862b021618cc29c85cf0226015c9688bf517f60324381840d0c29015e1a7825f07c6332c667805718c9044e1598bd5194e142c96880c910ea3162085c5db1202225487a90f11b1e4d4407387211a4904269b28d1308464d940898c0707c64b4466d832d191101be5d1810b021201bc5a5410b8bb614e4220936516f22ea40858103127a1c84209935082172edc5b5406f87c6042a014c02900de046409b8c5101de300209bc5390bb61094317876b1906040c481893c82334d94689406f823200a49b2806f25a20404077812586e20bf2037c137177618ac22084250bb6052c29c8103024a24f41988317061a0c4c037414b884a1dac60b4137826e176c0a58bd5260647c43068bf50c56080c5e38bfb2126151c4a78955111a20dc17d8a3c829718ac09b84250ed631e4212876b022a022a09bc35d024b040c17e41198052046421280ef25a20f8c9b28c1509ea30ba08cc02926ca301c089d3650b2604b2014c029022603bc5ac411387c60424085d2d116f22e0c0e18b6a82134d945d4402997462d2c2ed936516f200a421f8ba902262254878853902064d44390893c80534d945bc8ba916d600a484941078e4214e499540f9832e04dc00140f382060932077c53904b502be00480ad15b900e600a8127270a00e49c140ad8026005409385c9015e02b400840af80120774450401383ba005409385c9002602a400a81270012030c1a68441114202bc2e480e308be225487a8da51b1e068407380ef1032321a077c733094a252a071c0091809030e0048c54816f002461c824f193102be0048c2081530fa400cc015024e172440280a90c621874149865d0032006c4a640a9801202a400a8127015e00b4450835f07ae1f3c3e9877c815f005409380a9100a289468f8879101600aa054c0e3015102b631887fe8153005409380ad0f8a116c07783d7100a10dc2e48207015202bc0e080b6815f2e948ba80c28153005409380ad0f8a201421b811910f2493c05784690be202a2057c0af03f65052077c015024e02b406d861d0b9218dc3e7865c81b70024450802c815b005409385c9086e244c056818f04de08740f989cc815b005409388050b9210dc08c8879246a4de44e68469096202b2061d1c51352064205bca29094a4bbc8c98372815700240558c86815f10dc103818302ee02b43038190815b060c0bb80ae8157002465a8cd908420c8a00ac01526ce01a2053ccf9187a1c0c672401583ba0052037c77708c900560048cb5001200541f18cd91b06505a00ac06f26ce005462c802580de4bfc053806f0c3a4d9c00a8025046e209c8f08c25196e09d4653402580de4d9c00a857d07c600945ea40a780de4d9c00a8ab280df005402f806980121b6202fc0091969013600482a4807b49cc8b4803987fe376a00ac015007200f497884b70c3a08dc4138c6518e2029c12f403d8012321c01cc039002a00f497884b70c3a176c11b92690a42013441383410c56097c66d8c3109c6332a026ccf90c56261c672838d01c630f201ec0090072005401e83412622097c66c403d80120fa467b4039955a0054016861d046e00e4016801525e22af4085825e8073005401684b7158d00b60048adc802b00b48f28009190e00548f2802c802b002400a843d15ba30146c390f5112a032a016c009005a0774643402d802a1104210802d0c563474603872300521fc2016c015151e2b7c39193510053255c44f8240802b0fa40ee8011801233da007c009072900369888abc80170ffc8b440098bf60134006855107d2002c008800d001e002464e81551dee2f52008c00d0012004430980290c4e32dc55985290abe30942888014805300440068029196e085c64e4029801a2aca00ad13517a90046006800f16f10036026800d002200a4591869b14d1003600a83e900160024006869b19ca165410b8bf51dee341a006c03d00190056006800f172e29f433a88f311ea43c441b88ed07c603e2008c50d001f00a40078233161a0044016800f002a045458984f702f10046016800f002a045458e8179001e2c4c008800922e6036c579402d805a)) (q (ReplayFast.packedGroup 6 0x453c05c408ba26a17fc39d808b04b62f72045c0010e760a42042c1a71d3901de6bb808a808f17c48974001808e000202acfdf1e6a07847e24005a5520eb43568146800300041ee807a800300041ae80770a6a0ee406a808509aa09fc0008055008e0d7429a83b900ee035404281390b8a09ac00240d58ba20b5416b83cc80ef085c00085c104fe012c02a835d0662075c03b8217262a14e41dc80d5198a2df40898bd881ab09fc02a81d700ee00041ae9315009603940eb85a51faa03541338bbf16c631d40b5858481cb03b40d28bee81ab3f5413385cd18e501de13f804b00aa0d741b3819118ce32e45f18539034a099c1dc8fd480ab0d741fe8c0d26860dac1b38285008f175c000c367014e000402a81450c66039498a827f06d60d74198804700ee1824683868b08ca225444b90f1106e03545a0935316c503560b9804a80ef012c31980e500ee119c44b88372532119c44b8837143e153c6878d7717f501de233889521e22d2c5b593531751011e000813900aa34940a288530cc209fc025863301ca09f498a813f010e0dac1ae833107fa303434e8239006a11040d0840b05da12e402380ff0f9e0074001860908ca2264423807703d207b40b585a9172101de67d87bd19850156000836b06ba0d9c02a83fd1b460a1202ac35d02160d9c0088001028a04fc09c807b00ee015406a854d112a43c409c814501c603f49df851881fb12940d640778866033c532821d091e01dc44840d5841e109445380e280ab09fc0ba400186ba14d4000807b0cc21f8407884df200a35e42c4400187ba05ec47d85f70a6a1984067835d06ce0ee406a8149020203f422d84b300aa000206ac17b11f614d4330836b06ba03540a191cb092e1f84270417b8a6a09fc1b5835d06ce05ec16a813503020ff41dc82858ffa08cc80e418187ba0ee44cd87d3139e08041228fd51e4a0a0c7e9417b8a6a05240bd8181074a16220bdc18107ba1ff40bd421f89d6087c0f081e71fb5087e79881e31e4905ee7e58f3920be40740f3821f04ce05ea13fc3e7050a0d9c0149315013209fc149c8fb0be214fc38c8660851b1f348f641819af2060426f42858bb600a213fc027014d09f62f9927884f7273498242798876246213bccb702da2e7213ac44104f101b630e801500d909ce1aa834b02c9096e00883430215049626886350c3a1a040c180fb1375019e2ff92d100ce04941388c6918f6096c1fe8c5e84b711044768957113e14bc242825b16c909c631a8a0884b74c54607412580ce4b4429c91eb18fd019e092804b014e4b440338b6b253220dc44b852f04b5019e03382710c3a41f2138d2d11905019e09292d1160e16a42a3806704b74b441fe8c64824b1cec29c825b020217fc968812484bb30fc0b5804a8447315c0618c510c56088c5ae94410ed6305c12e8bbb04e24b44550427188821cac623425da2e60f74618422398a2030c9b38afb0c56110453180c5189a05842a385a900ce30c41958bbb034e27f20ecc71b0ffa08dc83641d5818614f462b41cb8876113a0aec10b06c60d840acc471048d045e29393b280db4b8456c40519e6a3dbc08b8f96808b13145fa404396b611dc5ca401b834e06a45ef4007800e12dc2ff802c800f006c0038655096e0444085401b800e195422984b700da011400d805300a2010c1b4847100b1010e22980070c7245a44d0865500da010c218940f05d2155c3b685090d4a1f8c26e4045896e05640614043808a010c828415987ca10c400381150caa376c2f882f1134a012c31c845324564e2c25b82c9242e334404482330f3a017a003c5ff024e00541f094231b5605640ae84310c7636fc003821c803712dc00d905082b3114c7d3843108a60f840ac85ff096e3ddc269801b005905761f085ff024e005422984311ba24a1c28d916882b3088c0ac85ef2455056610e822322ae0972003c4532642001c8b4401b822a034422980d90672049c00a928910c217bc0e5922b03b2056416582cd0b1607141538115024e005400d804b00b204543f0915527c207520acc4530862081c0ac932122d20574003841d0bea4a220acc453086217bc2fe8159251109be22b81cb1f4d09ae0eb82451fba0a147ea4263804e0faa130c2370e3642ca123c0590059051e02991528053091c12b83e707d200a440282b101ae10dc0a3821c8417082c18e87470e9e4362123c24704af0f9c03d42478a6a02640a7815101aa033c07e82470055094e0fb8296849b287c10b400980122e6a03dc00900f5012e004804a84970024450424580122cb202cc00900b109060048906846f0024a05423380123b02117c0090bc508b6004921e84570024609421f80122c0a10bc0091a09083e0048ba683e7002456141f18012289a0f5c0091599077600485b48393002466341c3801233620e0c009164d06d60048d0c835b002468841a380122d1a0cbc00917e1064e0048bd083230024670418f8012328a0c5c009161506260048caa830f0024657417f801232620bdc009162105e60048ae282eb002459a416f8012310a0b2c0091871058e0048b8a82b700245c9415580122dd20a9c00914f104de0048c6c826310ac107411f8c5e10fc0d293d322e20fbc98f41198b9615da083c0711bc503de26d865909b903ce004853119ed03be30e910d0159029e0048cf7014e) (q (ReplayFast.packedGroup 6 0xc0319196811b1ecc2c380f9204a41242618379023602347b5874902c5017604c808300ba049a046d0570b0e3f7203bc12715be023403b83e307ce2ad46c18aae80ef109421f8adf06aa117c44a90f51abe0f8c03b8ab6811b29cc1aa830307c629c2041c01703ee07f40374061810618c403083a1097e011a041c6310cc2475c25f8ebc80df1dd447d406d91f614c404d4063897e1f3c33040618c62166c1de85f10cb9016600b805903f618742348401128607f40a080cd008e023202cc01701de07dc00a806d024e0ef425f810e80af18d48b4840924e6024c09d80fb008e057a020c63522d2102447d935d07a1005e1f183e9002e00b40148017005a01041f38fab00f6015c0b280b71fea0d2c2ce810880af0f9c02f8017005a0f9c03d8fab0186093c1a38ff48083005c01683e71b463eac03d81c3018605e4031810a803f1f3c001401787d20454008801f002e070a00fc02d009a02ba00bc017005a0d4c22e804d00de007c101805904a2020a00fc02d009a055427b8146802f00b41a9845d03ee07f40438241009a005c0378895113643d48788871003e05540d184f70766369431788ef08de4d4409383b5035606bc3d987b70f76039c07487210dea4de414a80411a760184263900c803f00b402681f700b2064c00f870900ad01660168017113621c441a8895110a10ec1a981f703f6021c1bd803100261cec02c87e10fb21f3c0018091038202cc44580a1025502461bd81f703fa07ec0ef8087076e0a6414a86970122071c3c383970f323f0c49a88e303b9071e82d90190b0e08f409341c1847e0ed41368fb51fc23f7440887870d2624dc3cc41778b8609ea092c177024902be22e80ae804b0bc401240ef822a03ba056c115015906fe0538ac680cf019c04541b3868e0cec11540e581ca05d20d8c37100020dda07cc0f90ccd0516105831d028a0c743a18749217d06a61a98357067a31ba00ec01d1a0e06460c89029209a1d3c83041918322067e3a4874b2045064681b90272096062e3a6923683130ff411481b6830f075c1228fee8303075c1228fec82ff004406182df042d05ee39d801282f3093c02f4171a806501a0b3c8bd0309058e81282db20b1054e3ed83ea81ff0ddc0cf8378801300240bc818b02e20702004c00901fe05520a5cfc109f23efa0a4c45d022a032c0a44019a62a4d9c00c410d8c32233c0b585a90a8e083443f40bd8c5e00ca037c06f02fe10940aa406f884210a40b14027822a02f2009c06f02ea009c0e1804d00be04541f480110026108413c820f112e20dc7648216804f01bc0ba83e7029600b40378109004e05d40d6859d002201ec085802901860cd411982d92015009e0e1805f06f6052c008802d00f610ec0378175021215f4013848301c606c40d9810d0462039c0f7414b80de0fa40ba41478172049a05ec0fd017a05ba060c0c1042d03b605c80e280df03b403780e30386004405c81ad0c561ef49f983ef04e903b603781c301c617fc034805f128202e40d640838172061a037c10900de070c076802d009a017c0d284450c5e360c0d6814701124e7c0b680830369051e0e181a5088a03b4016804d00be0dec1c0810d90b6222411983b681db070c1f2805f06f60694222838110b622241db823325a60434107406f81da04240a4806f03860694053843b0702216c87a8889112a051c22f83ef084a108c1e183b7041e030c0d6826501ae00049238601065208ca0a3c0a7028e0d1c0614147814e070c198833b021634dc4ae872105de059c92381ac80df0524053805f0842070c1bd81a508760814317838100de216442d90f5035a22044048889112a0edca2e8147050e4e7a0a3c16102d205b410781b50c3e4da410c8797056a030a076c14701da05260e1801100d2017c21093d281db051c08480a703860694317811f1d3a00cc17b80ec828f1fdc084408d811a094a0a1c1030285051685d873f2179050e29c814c825f022c07140e5802203940d6810901b6038c21f812e81b7042404580da825f208c87a88950c41039600880b901c604240728d770215039600880b901c604241aa824b005a18bc2338033112a070c74181d8818302241a9804d00be108408a814b041e039409788951136226441a8847025602e40938143036a051406080c2828b3bdc0858211038606a4280414382da04de2d4937481cb042429380e4825f0d4c026805f08820822065c0110882013402f83e302ea032c44a90f506a6108408a83c71b4a103c0934113809a017a05ec0bd03d603240a940bd818202f40ad4111996e05a413b40e586b204ba05cc0e501710356220844b026d02e605c80070496035205cc0b9042d03fe0b5818881fb02fc0608b5c81730354072863901724e2c0e1820f021210a46b180bf10a220dc41a88970396004499080e70222101408540b98172017a072c0ab0781035605c80ab005a022c2ff807b01aa03f4084817500be14ec072820f065e085a07ec02d0bfe110406a40e582023034190814c817301a405c80690116042407280690202073c076c59d0215039603481f50bfe045406a8441041e030c19a8bc3042d02ae0df87310f9e17240df938501564c1c33085f10a12351a055d38501ce1ecc1f383e31cfe2694055801081ab029c0f940b9819e0404000869d181a102c0e381cd05ba) (ReplayFast.packedGroup 6 0x2e0368aef070900160038005007a006431a861d007204944a1846901a6033420a800a807b00140038063090600b2002c045000a015c0344005808a031404180450656001c0388059018a063421a92b90096001402e803d1b7e016c04b80c8800b03141d2839f075206340be8a63086a4ae430e86350ee625f487780050bae19743f080f7020e020493940718a7a01c2041c00103ea0622039c421002101c600380fe808b001c1f5804500e601c40038115011a020ca1b408d822a001c06c943680e301cc03880d90107034413740718096001c0228093022a01cc0ed808c808b001c038804500e6001c016808301b247940644083805a020c039405da1d642d468c404580e6017406b9135013e06cc022409f81a6020e003867b07d50176003802d00ba10dc0a9405d800e0172039c00700e6020c873805d013e020c8738073000e032405b852106a103261bc84ec816f02dc29b9022816f439c0039436813f020c873807300b2012c00380930a7a025e1bc808d81123cb2041c00700e600b402583eb08ae18ec87e80e7012d01ce003807187fa0faa02ed13521d500f630e86350079016602c8073027a482c4a140598c6a49cc8b4807107fe485a02bc22707fa0232022c007014d010e05b820e808309cc0844001808218cc29c871f0002175c020400181be01740218d0b00860174220800101ca03a4198944108ca225c41b928f1745010e04180410a86020c02091f1008617c40208539010601b48f684a502721c42021c05901060104318809f0c9e03ac30680e901c2015c00083310e36029c8369441008a010ca2e8897106e4a6410a8c4d019233fa075c08326c6010202cc057014e020c02093490002038419880591a0d027e020861b26c6020e2e0804080bb037c04180e901c20004020833101d6027c0768bfb00ba03b45a540eb80821c5c041c0410bae03ac02080ef027e251407a80eb00021c6c0748083034e15f407082011fbd03be07480ef0b5203ac041857d01c2015c00080f901be03d43b0822314c643d46878895072103e638d81a70afa38ac1008f271bea079c7db83a507460e7c0d88fe7061e0a0c7f540ef81d603a404181a70afa03ba07ac0eb010615f4074800101be010c3b0822310b243d441b889512520e4468340ef81c208047ed40ed8ec2510487a889528b903ae19880e9010604540008057037e477c1e340838106038402082591695020e2be80e100ae000419880eb0e6a037c1ee8083273903ae07080eb17f6185c07480e100020cc406f8bd50f3e0fd45dd824f037503ae02085cd01d503a602583e30082012c2ed80412692012c07480ec80b3016462b40e981d20102075c61b01d503b6025805707ce098c05340eba3e20102074c099052503969a4804081c3010429e8057226a06c2021c04316ba1c0c5cb40df80ae029a063c5ef0be2170492c40c387fa00b2060c33b021502ee07188a7035902de0b48112816b1c6c11b90c08167022c057c0e3034a070a050c17500be06d40e1820f08521efc94781ad109643d41c080ec81373f040b88f68812f03040084093a26a0d4c36f40918b7e01b203dc86906ae2fa203bc3e907c600441ac8012802b00540934063809a02b2030c06326620182031c3e9226a06a2030c3e900c20d040084061a26a042a02bc9af008100961b68025005a14dc3fd866106da00942eb802c804b0f9429e8369004a015c07e836d01c20d8c39d81d500be093c7af92bb257e3eac9dc4057a5e6009e39d83e10025009629e8025009601841b4836d066205bc0f8829f0112112c0138007032e0814075881900d2216442e818f11b2504441a887110fa093c21382c106fa0dfc095823505360a541828691017602d41348056804f05bc013815b0856044c0b4824f018e04c2012c06106d214f4026816f031e0a7c1278427004a009c0ad8185040621cc96a81c92622059c0cb4025831e0da40b7836306da10c40128cd1024e07440e48ff70209018629e815c80b3301c5d4843f1785010603d80630122117402083db00c1010610b809108ba018c03d800100ee010402c40778122042c03b806300f6038c257889507b643d4025876112f606b2048c07b00c60f64053408d825e004a031c17b00c6095c07240778002030a031c00102ba0db4084808b01c6030c24681c280c30d94072405d9bae4a6202cc0a70216030c690820e80af1c94336404188ae0fe415e85ef22d243f40e2813501bd000e1f480630005005e5a18a8b17f21cac5f6400383fa07dc00b809703f6010400b81fb03be07f402b80770fb207dc04c8061024e1f3c07c84b902320f8c2bd800300ba0f9c02c8331162e03d42c38bdb1b322f3a03bc66120ce417c7e584c7045a40fa02cc1fb03fa07dc00b805900ba0f8c0308099010e025c03b84670107199444a407787ce01045438b3f17d22f2c1ab8429022e2f8a02bc05d00b2005c0fb81fd03f60f8c1f387e10fa618cc32e89cd098603e4093805704c62f9a031c01703fa4cba02ec0170a7a0264041812700b20174031917307c62dea031c1fd002e016404c8083024e01dc04681f70a620d6421f81270c5a11bc233889521ea018c6ab408da2e604b202ec05d084a10fc0fe801700b202640418077024e18b40fb83d50d6234ac44a90f51afe341c1ac853100c7039c093827d011a)))) (q (q (ReplayFast.packedGroup 6 0x1ac01380310125007600780010039009e6bc89230cc50016009805b001e0164022804d0be600540258005226a019401d8001012200d402f8c0d07fa040403b808100d6145c8ca84b91372442c013806716d231f44e08cf8804f011402a805700c60054025800f0002007c0139237203d018e00780012045015e00a804b001e015c17a8f8f00c6062c7c84063801e000400f4057a02a403c0c5900c80ab00047c18fbb05ea3ef2026c00f00260132017c001001e053c4008062804f067c013874d2095008e0098022805733c46848d51174100960888b36802b004c02a8001001e0264264814f005e022c03c84df078a01f4015806907ce0f8c3e7801504c606e4038401580aa029a001c01300ae004c037800300260f8c1f381ff002a314c0098033004a0f3c2c4409d86ae149c05f92a50ed1026e009805680ab00cc02a4057807a015a03cc00f0fc201e2042c441010a109404d8bc718020954603409b884a229c6c08d02810b2e8c0428b4a812f3a745f48d4f169102463f080130121006e00d8cd3034a2ffa018cba91a1e00c4603405f8002017a049ccf1288e3202048c00f005d0236212945c806f00dc11d408b899202940a74019868e088a003c019000d021e06380068107096400340818122001a037c06f000d01fe4e8800680f34cf40034077844a001a03ac143000d01ce8de800680e305dc003406d8cb6001a023c047000d01a69a4800680cb09c400340639a4a001a02fc1b7000d0176147800680b7349c0034059935e001a02bc8fb000d01564df800680a724f4003405190a6001a026d1ab000d012638f8006808b14f40034043a256001a020c633000d00f630d8006807718d400340338a62001a017c661000d00b632b8006805318740034027a052067c81340238a86001a00fc00720524134830874f2072008c82c86610756007a011c1612052413483081df0046015479a84db0516491480a40238982410c11780751f2d004e2eb8006801f14e4003400b8016001a004c065000f00240718013000e00b401983e108a2008c007802f0002017c0e18f5106f60994963402387ca004a007c027046e004c1f280330052009c0848007005a000438d803b028a1cdc0098451001e0f84081802f03be00243f187cf092a053c8898023007a273c0c34023804e001c01680010e36008c130403d805e077c01381090012001c01680010e9e273c0c0403b800e14d4016400f804e001c0168001085a003a019c033000e06fc01781df07c200ea019c45d002500be01781748053004c1f080290da6481c03f802f004e0424003802d02ea1f840598fe4805f0fa40094029804e00a401787e1001d00be1f28029805e001c0168029006500be013871b046e00bc95b803d0fc242b41409096807b001c01680010fc2430201dc027021200240718175015e263c085402f800e00b4000802e804f009c0094025a00a15c427040138012001c0168001014e038c012805f00e600f400981c30e764f4c0ba8029007500f61f1803382ea00cc003802500be00b4053800901c6110403c86888067001c012805f005a029c0398009017500961ee802507ce05d2012c013000e070c00480e30c5e00b40538001015e00cc08f8e9d04b609943394023a74a4292008c0010092008a004c00700ae00b2003c007004e0044003873b00260f8c1d7817502920022003c00702ea0fa412540098012038a003c24b004a044c08a8007024e038c4a080098012070a012c3e1022a001c09391730385001e05c80e304960f84125804d03be001c1078113014210a42dd85bd10960f2c10b4007822a091c0848f7902ba077c218800706ae3cb490b819d0145001e08a8007002a022402540078b8a0f844e881150862001c02083e90a66009402182370e3600f46ed85f1145247cc2508eb8807b012c0438115007a01449ea915103a5010e012811513a201041f48533048e12940438053008a010c3b34045800e12840224053822a274429983bd048d01160258431000e081c234821f08da17d4090912c8087012c299863713a2021c0fc803d03ce01340cd80431f7a04747c14043809a0364218820702ae065410d91c700fe26d420d84190c161414342810a804b04544e880248083021c218804113b64fec76c86a722a6060c6e94041822a27440208247010e001c02593fb1db21a9c021915323e6014c10f40438a960a32020c08712cd00f604381f903ca00f2012c02502b100f67c2811d1fad00ee3fe80410169008e027815080334d9c054400987c20024002817f041d00261f1800907ba006401691350046012c008820f01aa017c0b4824d106e225c0608208803300441ee83e301b6012c08a800908ae18ec77b821101aa083c021811322d209340d0884f106e211c44b81e9041214cc091812901350026004801901b5002698880b9003204240458069000e00240258127036a001c084808b041e00b40898429251e16a404e4019818604541f08018806316a430b816b0a8e18ac101844d123a25dc4f6856510b21ed441b88cf0792158c086869f0076122c407879a803301a402f803102ea06d40bd8019005a05b401e820f27ce4e2c4278127108e04da018c73b002601a40da805f008a01a401680ad041e0354016807700620042022c1bd003100f60028019805a038c39d80cb0025) (ReplayFast.packedGroup 5 0x11045b5872306b24e2c5c190e1112a43c43f687b314a9002e000800900520034025800b003606845a581a5034e2e0c0438126801700040228007009600542208359007a18342fb85f50052109439589e9273a225c41b82132532037412e801700160c7c661401580020114003844106b200f40148015084a1cac9ce8897106e4a646398f79002d00560148014801b0004004802900060684006801a802b00545a5400d800e000400181a108820d64212872b273a225487a800c8037001c5a58da521ea225428e40198156049c988800900522e0c12f8220802b01140038b6b1ef22ea2006cda517e9001e03f81bf0002006c025801501562b64113800d000e006489a84f51559001e0148001000e00e200ac083000229f40008a8f000210fc56886190406006400e8895112e20dc109801522f50076022800115be0d54046401b8002006c04d8ad4803701140008adf00364a6441b88970c41006e000808314f90056000804521e243d456f824300290036000800d151d006600083d2802b4d4c01b4011808a06c2007c0890139002e687835901790016027858e8003008c00780410092006400080111b59000600a800500b2003c0098001001601d404884e1012a01ac00c871b019e260c00485f7003609241ee845a8037003c00980910002135c005814d188200d200ac0130122003c26b84e10002002c0a68c4100320c1c01a400b8082003c00c871b019e004c04884e1011e02540058309001217dc2fa806d008e0124000806b000a005409982e305a200bc8e9801b033200741929233007e1ae200ec40908aa517a00dc01901220c2438d82e1001217dc2fa800100d64aac01a4019801e004c02e802700321f840784019804e003c000801d0e42024401887370076341c00f80190936408a00cc00f00820124009806d1a0e008400080750162002c004860d0bee17d402c8015009601ac0028019162e00ac01291cd07ba006c7ea82891fb900ae0f1802b012e16a41f6847519d500967df818b1f81008600a800f033200940a5401980b24aac00c80a6803f009c00e8091001e0104024801300da000401880750e6e00242fb85f5002a012c035801f20c240a47e282890332008495590148077003c0008190803b009c0078009005e198c09984c3003900c60078013004e01040368059002a012c00080050e4202440058aef029a02c401840358002460a018c085014d009e0078013008201240089153004e12e402880730206472a013c00f0022010402491530d4e004c000814f0a8a144c0a280150096003c020801300da001402c8001029e040c008804922a61a9c9fd92a90012)) (q (ReplayFast.packedGroup 3 0x11489a80291752001c0228d0709fe3222001c007001a149c007804b000644d403080330022408a001c0010012003c0258013001a002c0148003171a000400381a10a4e005401e8029017e2fac0798ced1b4a3a747b48d4110b21c84a01883700a61da4002855d2065003e005800900522e34003800d0016002401e8ced02d6003a006cce50017001c000800906b211040059135001a1094395939d112a225c8788017009602ac988812711da424c62e4017906e00f40b9400d8012010c003800100160d64004803d0be200a42938b9f00260054006801900950036000800d0b52049a00ad05f005a4122006c007226a) (q (ReplayFast.packedGroup 1 0x11046838ec91d9e212c87a90f1001a049c31587f10e42014c0738d7f00f500360038041008a341c2f88ec9109625ac603400b808a33e2002c04519f2) (ReplayFast.packedGroup 0 0xfe00240018013000a002c022803300522ea40008045000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34062 : (runProg 6 (evenMask 217) (s34062,get4 s34062 0) p34062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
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
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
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
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h16 h20 h62 h63 h64 h80 h84 h92 h100 h102 h103 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have good : Claims4 f s34062 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3318,(R (R Z7406 u16 16) u80 80),(R u1 Z3 1)⟩,⟨Z618,Z4471,Z618,Z618⟩,⟨(R u93 Z1485 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),(R Z6292 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u65 Z129 65),Z3564,Z7503,(R u65 Z129 65)⟩,⟨(R u20 Z990 20),Z4770,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5573,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),Z6456,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3765,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1170,(R Z4970 u102 102),Z1170,Z1170⟩,⟨Z1946,(R Z5803 u102 102),Z1946,Z1946⟩,⟨Z2744,(R Z6652 u64 64),Z2744,Z2744⟩⟩,⟨⟨Z495,(R Z4086 u102 102),Z495,Z495⟩,⟨(R u29 Z1267 29),Z5132,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2193,Z6080,Z2193,Z2193⟩,⟨Z2890,(R Z7030 u64 64),Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3352,(R (R Z7425 u16 16) u80 80),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),(R Z4595 u102 102),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1501 29),Z5438,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R Z2381 u102 102) u126 126),(R (R Z6321 u16 16) u80 80),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z206 1),Z3620,Z7575,(R u1 Z206 1)⟩,⟨(R u29 Z1050 29),(R (R Z4811 u62 62) u126 126),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1789 u36 36),(R Z5619 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2531 49),Z6534,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z363,Z3821,Z363,Z363⟩,⟨Z1193,(R Z5025 u102 102),Z1193,Z1193⟩,⟨Z2030,Z5964,Z2030,Z2030⟩,⟨Z2787,(R (R Z6733 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z512,(R Z4154 u102 102),Z512,Z512⟩,⟨(R u92 Z1344 92),Z5179,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2240,Z6132,Z2240,Z2240⟩,⟨(R Z2971 u62 62),Z7085,(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3427,(R (R Z7454 u16 16) u80 80),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4685 u62 62) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z5475 u102 102),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨Z2446,Z6354,Z2446,Z2446⟩⟩,⟨⟨Z263,Z3675,(R Z7681 u64 64),Z263⟩,⟨Z1117,Z4852,Z1117,Z1117⟩,⟨(R u100 Z1853 100),(R (R Z5661 u62 62) u126 126),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u49 Z2579 49),(R Z6566 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z392,Z3857,Z392,Z392⟩,⟨Z1209,(R Z5064 u102 102),Z1209,Z1209⟩,⟨(R u100 Z2075 100),Z6004,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2844,Z6800,Z2844,Z2844⟩⟩,⟨⟨Z547,Z4230,Z547,Z547⟩,⟨(R u92 Z1389 92),Z5228,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u124 Z2274 124),Z6194,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3028 124),(R (R Z7194 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3467,(R (R Z7474 u16 16) u80 80),(R u1 Z92 1)⟩,⟨(R Z933 u84 84),(R Z4742 u102 102),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5527,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2486 u80 80),Z6418,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨(R Z297 u102 102),Z3729,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1140,Z4907,Z1140,Z1140⟩,⟨(R u100 Z1870 100),(R Z5720 u102 102),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨Z2626,Z6610,Z2626,Z2626⟩⟩,⟨⟨Z459,Z3990,Z459,Z459⟩,⟨Z1235,Z5104,Z1235,Z1235⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨Z2874,(R (R Z6933 u16 16) u80 80),Z2874,Z2874⟩⟩,⟨⟨Z567,(R (R Z4362 u62 62) u126 126),Z567,Z567⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5256 u62 62) u126 126),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u45 Z2298 45),Z6244,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 (R u92 Z3096 92) 124),(R (R Z7304 u16 16) u80 80),(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3323,(R (R (R Z7410 u16 16) u64 64) u80 80),(R u1 Z11 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4508 u62 62) u126 126),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),Z5419,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2326 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u20 Z158 20),Z3575,Z7527,(R u20 Z158 20)⟩,⟨(R u20 Z996 20),(R Z4775 u102 102),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R Z1734 u36 36),(R (R Z5582 u62 62) u126 126),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2518 113),Z6464,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3793,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1175,Z4984,Z1175,Z1175⟩,⟨(R u103 Z2010 103),Z5839,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2756 u62 62),Z6660,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z500,Z4100,Z500,Z500⟩,⟨(R u93 Z1287 93),Z5142,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z6090,Z2209,Z2209⟩,⟨(R u49 Z2907 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R (R Z7429 u16 16) u80 80),(R u65 Z32 65)⟩,⟨Z741,(R Z4608 u102 102),Z741,Z741⟩,⟨(R u29 Z1506 29),(R Z5445 u102 102),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3637,Z7612,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z4819,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 (R u100 Z1798 100) 103),Z5632,(R u103 (R u100 Z1798 100) 103),(R u103 (R u100 Z1798 100) 103)⟩,⟨(R u113 Z2552 113),Z6542,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z3826,Z372,Z372⟩,⟨Z1197,Z5038,Z1197,Z1197⟩,⟨Z2050,Z5974,Z2050,Z2050⟩,⟨(R Z2810 u39 39),(R (R Z6779 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z522,(R (R Z4182 u62 62) u126 126),Z522,Z522⟩,⟨(R u92 Z1349 92),(R (R Z5188 u62 62) u126 126),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2246,Z6152,Z2246,Z2246⟩,⟨(R u124 Z2986 124),Z7090,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3439,(R (R Z7461 u16 16) u80 80),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4702 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1567 29),Z5488,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6374,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z267,Z3691,(R Z7781 u64 64),Z267⟩,⟨Z1122,(R Z4869 u102 102),Z1122,Z1122⟩,⟨(R u100 Z1858 100),(R Z5676 u102 102),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R u49 Z2590 49),Z6578,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z401 u80 80),Z3875,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u20 Z1213 20),Z5069,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z2107,Z6012,Z2107,Z2107⟩,⟨Z2852,Z6811,Z2852,Z2852⟩⟩,⟨⟨Z554,(R (R Z4247 u62 62) u126 126),Z554,Z554⟩,⟨(R u92 Z1395 92),Z5235,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u124 Z2278 124),Z6206,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3079 124),(R (R Z7200 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3496,(R (R Z7479 u16 16) u80 80),(R u1 Z102 1)⟩,⟨(R u20 Z942 20),(R (R Z4749 u62 62) u126 126),(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z5535,(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2492 49),Z6426,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z302,Z3735,Z302,Z302⟩,⟨Z1144,Z4923,Z1144,Z1144⟩,⟨(R Z1894 u39 39),Z5733,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u124 (R u100 Z2662 100) 124),Z6620,(R u124 (R u100 Z2662 100) 124),(R u124 (R u100 Z2662 100) 124)⟩⟩,⟨⟨Z471,Z4024,Z471,Z471⟩,⟨Z1242,Z5111,Z1242,Z1242⟩,⟨Z2171,Z6050,Z2171,Z2171⟩,⟨Z2878,(R (R Z6938 u16 16) u80 80),Z2878,Z2878⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4380,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5264,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2305 45),Z6256,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7319 u64 64),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3327,(R (R Z7416 u16 16) u80 80),(R u65 Z20 65)⟩,⟨(R Z693 u16 16),Z4530,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1493 93),Z5425,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),(R (R Z6309 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u100 Z176 100),Z3595,Z7552,(R u100 Z176 100)⟩,⟨(R u20 Z1005 20),Z4799,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1752 100),Z5594,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u49 Z2523 49),Z6472,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3799,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1180,Z4997,Z1180,Z1180⟩,⟨(R u103 Z2021 103),(R (R Z5855 u62 62) u126 126),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2764,Z6674,Z2764,Z2764⟩⟩,⟨⟨Z504,(R (R Z4115 u62 62) u126 126),Z504,Z504⟩,⟨Z1304,(R Z5159 u102 102),Z1304,Z1304⟩,⟨Z2215,(R Z6100 u64 64),Z2215,Z2215⟩,⟨(R u113 Z2934 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3392,(R (R Z7444 u16 16) u80 80),(R u1 Z37 1)⟩,⟨Z750,Z4649,Z750,Z750⟩,⟨(R u93 Z1529 93),(R (R Z5452 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2409 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z247,Z3644,Z7661,Z247⟩,⟨Z1091,(R Z4829 u102 102),Z1091,Z1091⟩,⟨(R u103 Z1809 103),Z5639,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2556 113),Z6550,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z379 u16 16),Z3843,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1201,(R (R Z5045 u62 62) u126 126),Z1201,Z1201⟩,⟨(R u103 (R u100 Z2061 100) 103),Z5984,(R u103 (R u100 Z2061 100) 103),(R u103 (R u100 Z2061 100) 103)⟩,⟨Z2820,(R (R Z6786 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨Z531,Z4198,Z531,Z531⟩,⟨Z1375,(R Z5213 u102 102),Z1375,Z1375⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6168 u64 64),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R Z2997 u126 126),(R Z7106 u64 64),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3455,(R (R Z7465 u16 16) u80 80),(R u65 Z69 65)⟩,⟨(R u20 Z898 20),(R (R Z4714 u62 62) u126 126),(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R u93 Z1581 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2467,Z6394,Z2467,Z2467⟩⟩,⟨⟨Z281,Z3710,Z7804,Z281⟩,⟨Z1131,(R (R (R Z4874 u62 62) u102 102) u126 126),Z1131,Z1131⟩,⟨(R u100 Z1862 100),Z5693,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u113 Z2604 113),Z6588,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z405 u80 80),Z3883,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1217,Z5090,Z1217,Z1217⟩,⟨(R u109 Z2121 109),Z6020,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R Z2864 u64 64),(R Z6828 u64 64),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z558,Z4318,Z558,Z558⟩,⟨Z1403,Z5242,Z1403,Z1403⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6216,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,⟨(R u124 Z3086 124),(R Z7286 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3512,(R (R (R Z7485 u16 16) u64 64) u80 80),(R u65 Z115 65)⟩,⟨Z979,Z4756,Z979,Z979⟩,⟨(R u92 Z1650 92),(R (R Z5540 u62 62) u126 126),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u49 Z2505 49),Z6434,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z322 u39 39),Z3756,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1148,Z4933,Z1148,Z1148⟩,⟨Z1927,Z5739,Z1927,Z1927⟩,⟨(R u49 Z2682 49),Z6630,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z478,(R (R Z4043 u62 62) u126 126),Z478,Z478⟩,⟨(R Z1249 u84 84),Z5120,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨Z2183,Z6062,Z2183,Z2183⟩,⟨Z2882,(R (R Z6944 u16 16) u80 80),Z2882,Z2882⟩⟩,⟨⟨Z593,(R (R Z4416 u62 62) u126 126),Z593,Z593⟩,⟨(R u29 Z1470 29),(R Z5280 u102 102),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2314 109),Z6268,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7391 u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R (R Z7420 u16 16) u80 80),(R u65 Z24 65)⟩,⟨Z714,(R (R Z4547 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1497 93),Z5431,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u100 Z185 100),Z3616,(R Z7565 u64 64),(R u100 Z185 100)⟩,⟨(R (R u20 Z1014 20) u28 28),(R Z4804 u102 102),(R (R u20 Z1014 20) u28 28),(R (R u20 Z1014 20) u28 28)⟩,⟨Z1765,Z5603,Z1765,Z1765⟩,⟨(R u49 Z2527 49),Z6484,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z356,Z3816,Z356,Z356⟩,⟨Z1184,Z5006,Z1184,Z1184⟩,⟨(R u103 Z2026 103),Z5956,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R Z2783 u102 102),Z6694,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z508,Z4134,Z508,Z508⟩,⟨(R Z1328 u28 28),Z5172,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2236,Z6118,Z2236,Z2236⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7078 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3399,(R (R Z7448 u16 16) u80 80),(R u1 Z41 1)⟩,⟨(R Z774 u80 80),(R (R Z4667 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1553,Z5459,Z1553,Z1553⟩,⟨(R u109 Z2421 109),(R (R Z6344 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z256,Z3651,(R Z7672 u64 64),Z256⟩,⟨Z1108,Z4842,Z1108,Z1108⟩,⟨(R u100 Z1848 100),(R Z5654 u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2575,Z6558,Z2575,Z2575⟩⟩,⟨⟨Z385,Z3850,Z385,Z385⟩,⟨Z1205,Z5058,Z1205,Z1205⟩,⟨(R u103 Z2065 103),Z5996,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R Z2835 u127 127),(R (R (R Z6792 u16 16) u64 64) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨Z542,Z4212,Z542,Z542⟩,⟨(R Z1382 u28 28),Z5218,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u100 Z2270 100),Z6178,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u63 Z3016 63),(R (R Z7188 u16 16) u80 80),(R u63 Z3016 63),(R u63 Z3016 63)⟩⟩⟩,⟨⟨⟨Z88,Z3462,(R (R Z7469 u16 16) u80 80),Z88⟩,⟨Z928,Z4734,Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2478,Z6410,Z2478,Z2478⟩⟩,⟨⟨Z290,Z3722,Z7833,Z290⟩,⟨Z1135,(R (R Z4892 u62 62) u126 126),Z1135,Z1135⟩,⟨(R u100 Z1866 100),(R (R Z5700 u62 62) u126 126),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u113 Z2614 113),Z6602,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3958,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1221,Z5096,Z1221,Z1221⟩,⟨Z2136,(R Z6028 u64 64),Z2136,Z2136⟩,⟨Z2870,(R (R Z6886 u16 16) u80 80),Z2870,Z2870⟩⟩,⟨⟨Z562,Z4341,Z562,Z562⟩,⟨(R u92 Z1440 92),(R Z5249 u102 102),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u100 Z2286 100),(R Z6232 u64 64),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R (R Z7298 u16 16) u80 80),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3534,Z7489,(R u65 Z125 65)⟩,⟨(R Z984 u84 84),Z4763,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5557 u62 62) u102 102) u126 126),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u103 Z330 103),Z3761,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1158,Z4960,Z1158,Z1158⟩,⟨Z1936,(R (R Z5748 u62 62) u126 126),Z1936,Z1936⟩,⟨(R u113 Z2713 113),Z6640,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z488,Z4062,Z488,Z488⟩,⟨(R Z1253 u84 84),(R (R Z5125 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2187,Z6070,Z2187,Z2187⟩,⟨Z2886,(R Z6958 u64 64),Z2886,Z2886⟩⟩,⟨⟨Z600,(R (R Z4462 u62 62) u126 126),Z600,Z600⟩,⟨(R u29 Z1475 29),Z5294,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z6282,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u124 Z3309 124),(R (R Z7402 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3319,(R (R Z7407 u16 16) u80 80),(R u1 Z4 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4487,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1486 93),Z5303,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2323 109),(R (R Z6293 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u65 Z130 65),Z3566,Z7505,(R u65 Z130 65)⟩,⟨(R u20 Z992 20),Z4771,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5575 u62 62) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3767,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1171,Z4974,Z1171,Z1171⟩,⟨Z1948,(R (R (R Z5805 u62 62) u102 102) u126 126),Z1948,Z1948⟩,⟨Z2750,Z6654,Z2750,Z2750⟩⟩,⟨⟨Z496,(R Z4088 u102 102),Z496,Z496⟩,⟨Z1278,(R (R Z5136 u62 62) u126 126),Z1278,Z1278⟩,⟨Z2197,Z6082,Z2197,Z2197⟩,⟨Z2891,(R (R Z7038 u16 16) u80 80),Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3353,(R (R Z7426 u16 16) u80 80),(R u65 Z29 65)⟩,⟨(R Z721 u80 80),(R Z4596 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1502 29),Z5439,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,(R (R Z6322 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨(R u1 Z207 1),Z3632,(R Z7577 u64 64),(R u1 Z207 1)⟩,⟨(R u29 Z1051 29),Z4814,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R Z1791 u39 39),(R Z5620 u102 102),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2532 49),Z6536,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z365,Z3823,Z365,Z365⟩,⟨Z1194,(R (R (R Z5027 u62 62) u102 102) u126 126),Z1194,Z1194⟩,⟨Z2044,Z5966,Z2044,Z2044⟩,⟨(R u63 Z2796 63),(R (R Z6749 u16 16) u80 80),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z513,Z4162,Z513,Z513⟩,⟨(R u92 Z1345 92),(R (R Z5181 u62 62) u126 126),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2241,Z6142,Z2241,Z2241⟩,⟨(R (R Z2972 u60 60) u62 62),Z7086,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3430,(R (R Z7456 u16 16) u80 80),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4686 u62 62) u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1564 29),(R Z5476 u102 102),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2456 u64 64),Z6362,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z264,Z3679,(R Z7684 u64 64),Z264⟩,⟨Z1118,Z4854,Z1118,Z1118⟩,⟨(R u100 Z1854 100),(R Z5673 u102 102),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2586 49),(R Z6568 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z395,Z3861,Z395,Z395⟩,⟨Z1210,Z5066,Z1210,Z1210⟩,⟨Z2076,Z6006,Z2076,Z2076⟩,⟨Z2846,Z6801,Z2846,Z2846⟩⟩,⟨⟨Z548,Z4235,Z548,Z548⟩,⟨(R u92 Z1390 92),Z5230,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2275,Z6196,Z2275,Z2275⟩,⟨(R u124 Z3033 124),(R (R Z7195 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3489,(R (R Z7475 u16 16) u80 80),(R u1 Z99 1)⟩,⟨Z934,Z4744,Z934,Z934⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5528,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R Z2487 u80 80),Z6420,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨(R Z298 u102 102),Z3730,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1141,Z4916,Z1141,Z1141⟩,⟨Z1871,(R Z5721 u102 102),Z1871,Z1871⟩,⟨Z2628,Z6612,Z2628,Z2628⟩⟩,⟨⟨Z465,Z4007,Z465,Z465⟩,⟨Z1236,(R Z5106 u102 102),Z1236,Z1236⟩,⟨Z2158,(R (R Z6042 u16 16) u80 80),Z2158,Z2158⟩,⟨Z2875,(R (R Z6934 u16 16) u80 80),Z2875,Z2875⟩⟩,⟨⟨Z569,(R (R Z4363 u62 62) u126 126),Z569,Z569⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5259 u102 102),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2299 45),Z6246,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R (R Z7305 u16 16) u80 80),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3324,(R (R Z7411 u16 16) u80 80),(R u1 Z12 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R Z4518 u102 102),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),Z5420,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2328 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z163 u36 36),Z3589,Z7533,(R Z163 u36 36)⟩,⟨(R u20 Z999 20),Z4777,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1735 u36 36),Z5587,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2519 113),Z6466,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z343,Z3794,Z343,Z343⟩,⟨Z1177,Z4986,Z1177,Z1177⟩,⟨(R u103 Z2013 103),(R (R Z5841 u62 62) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2757,Z6664,Z2757,Z2757⟩⟩,⟨⟨Z501,Z4108,Z501,Z501⟩,⟨(R u93 Z1292 93),Z5143,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,Z6092,Z2210,Z2210⟩,⟨(R u49 Z2908 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R (R Z7430 u16 16) u80 80),(R u65 Z34 65)⟩,⟨(R Z746 u16 16),(R (R (R Z4614 u62 62) u102 102) u126 126),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1508 29),Z5447,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),(R (R Z6330 u16 16) u80 80),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3639,(R Z7622 u64 64),(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z4822,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u100 Z1799 100),Z5633,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2553 113),Z6544,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z374 u16 16),Z3827,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1198,(R (R Z5040 u62 62) u126 126),Z1198,Z1198⟩,⟨(R (R Z2052 u36 36) u39 39),Z5978,(R (R Z2052 u36 36) u39 39),(R (R Z2052 u36 36) u39 39)⟩,⟨(R u103 Z2816 103),(R (R Z6780 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z524,(R (R Z4183 u62 62) u126 126),Z524,Z524⟩,⟨Z1353,Z5208,Z1353,Z1353⟩,⟨Z2249,Z6154,Z2249,Z2249⟩,⟨(R u124 Z2987 124),Z7093,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3451,(R (R Z7462 u16 16) u80 80),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4703 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z5490,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6378,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3704,(R Z7790 u64 64),Z270⟩,⟨Z1124,(R Z4870 u102 102),Z1124,Z1124⟩,⟨(R u100 Z1859 100),(R (R (R Z5678 u62 62) u102 102) u126 126),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u49 Z2591 49),Z6580,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z402,Z3880,Z402,Z402⟩,⟨(R u20 Z1214 20),(R (R Z5071 u62 62) u126 126),(R u20 Z1214 20),(R u20 Z1214 20)⟩,⟨(R u109 Z2110 109),Z6014,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2853,Z6812,Z2853,Z2853⟩⟩,⟨⟨Z555,(R (R Z4248 u62 62) u126 126),Z555,Z555⟩,⟨(R u92 Z1396 92),Z5236,(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u100 Z2279 100),Z6208,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3500,(R (R Z7481 u16 16) u80 80),(R u1 Z103 1)⟩,⟨(R u20 Z943 20),Z4751,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R u92 Z1637 92),Z5536,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u49 Z2495 49),Z6428,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z308,Z3737,Z308,Z308⟩,⟨Z1145,Z4926,Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5734,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u124 Z2665 124),Z6622,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z472,Z4028,Z472,Z472⟩,⟨Z1243,(R (R Z5113 u62 62) u126 126),Z1243,Z1243⟩,⟨Z2177,Z6052,Z2177,Z2177⟩,⟨Z2879,(R (R Z6939 u16 16) u80 80),Z2879,Z2879⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4386 u102 102),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (R Z5266 u62 62) u126 126),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2306 45),Z6262,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7327,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3328,(R (R Z7417 u16 16) u80 80),(R u65 Z21 65)⟩,⟨(R Z694 u16 16),Z4531,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1494 93),Z5426,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2333 45),(R (R Z6310 u16 16) u80 80),(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z178,Z3613,Z7553,Z178⟩,⟨(R u20 Z1008 20),Z4800,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R u100 Z1753 100),(R (R Z5596 u62 62) u126 126),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u49 Z2524 49),Z6474,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z347,Z3810,Z347,Z347⟩,⟨Z1181,(R (R Z5000 u62 62) u126 126),Z1181,Z1181⟩,⟨(R u103 Z2022 103),(R (R Z5858 u62 62) u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2773,Z6676,Z2773,Z2773⟩⟩,⟨⟨Z505,(R (R Z4116 u62 62) u126 126),Z505,Z505⟩,⟨Z1307,(R Z5160 u102 102),Z1307,Z1307⟩,⟨Z2224,Z6102,Z2224,Z2224⟩,⟨(R u113 Z2939 113),(R (R Z7075 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3393,(R (R Z7445 u16 16) u80 80),(R u1 Z38 1)⟩,⟨(R Z771 u80 80),Z4652,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1531 93),(R Z5455 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6338 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z249,Z3645,Z7662,Z249⟩,⟨Z1095,(R (R Z4836 u62 62) u126 126),Z1095,Z1095⟩,⟨(R u100 Z1845 100),(R (R Z5641 u62 62) u126 126),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u113 Z2557 113),Z6552,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z380,Z3847,Z380,Z380⟩,⟨(R u20 Z1202 20),Z5047,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u103 (R u100 Z2062 100) 103),Z5990,(R u103 (R u100 Z2062 100) 103),(R u103 (R u100 Z2062 100) 103)⟩,⟨(R u103 Z2823 103),(R (R Z6787 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z536,Z4200,Z536,Z536⟩,⟨Z1376,Z5215,Z1376,Z1376⟩,⟨(R (R Z2267 u36 36) u60 60),Z6170,(R (R Z2267 u36 36) u60 60),(R (R Z2267 u36 36) u60 60)⟩,⟨Z2999,(R Z7117 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3456,(R (R Z7466 u16 16) u80 80),(R u65 Z70 65)⟩,⟨Z908,(R (R Z4715 u62 62) u126 126),Z908,Z908⟩,⟨(R u93 Z1582 93),Z5499,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2472,(R Z6398 u64 64),Z2472,Z2472⟩⟩,⟨⟨Z284,Z3716,(R Z7807 u64 64),Z284⟩,⟨Z1132,Z4885,Z1132,Z1132⟩,⟨(R u100 Z1863 100),Z5694,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u113 Z2605 113),Z6592,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z406,Z3884,Z406,Z406⟩,⟨(R u20 Z1218 20),Z5091,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2122 109),Z6022,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2867,Z6863,Z2867,Z2867⟩⟩,⟨⟨Z559,Z4326,Z559,Z559⟩,⟨Z1404,Z5243,Z1404,Z1404⟩,⟨(R u100 Z2283 100),Z6222,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R u124 (R u92 Z3087 92) 124),(R (R Z7293 u16 16) u80 80),(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3527,(R (R Z7486 u16 16) u80 80),(R u65 Z116 65)⟩,⟨Z980,Z4757,Z980,Z980⟩,⟨(R Z1656 u80 80),(R Z5552 u102 102),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2506 113),Z6436,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z323 u39 39),Z3758,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1149,(R (R Z4935 u62 62) u126 126),Z1149,Z1149⟩,⟨Z1928,(R (R Z5741 u62 62) u126 126),Z1928,Z1928⟩,⟨(R u49 Z2693 49),Z6632,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z481,(R (R Z4044 u62 62) u126 126),Z481,Z481⟩,⟨(R Z1250 u84 84),Z5121,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨Z2184,Z6064,Z2184,Z2184⟩,⟨Z2883,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2883,Z2883⟩⟩,⟨⟨(R u92 Z594 92),(R Z4433 u102 102),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u29 Z1471 29),(R Z5281 u102 102),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2315 109),Z6270,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R (R Z7398 u16 16) u80 80),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3339,(R (R Z7421 u16 16) u80 80),(R u65 Z25 65)⟩,⟨Z715,(R (R Z4548 u62 62) u126 126),Z715,Z715⟩,⟨(R u93 Z1498 93),Z5432,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),(R (R Z6316 u16 16) u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3617,(R Z7566 u64 64),(R Z188 u84 84)⟩,⟨(R (R u20 Z1015 20) u28 28),Z4806,(R (R u20 Z1015 20) u28 28),(R (R u20 Z1015 20) u28 28)⟩,⟨(R (R Z1786 u36 36) u39 39),Z5604,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z357,Z3817,Z357,Z357⟩,⟨Z1187,Z5007,Z1187,Z1187⟩,⟨(R u103 Z2027 103),Z5958,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z6700 u64 64),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z509,Z4138,Z509,Z509⟩,⟨(R Z1329 u28 28),Z5173,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2237,Z6120,Z2237,Z2237⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7080 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R (R Z7450 u16 16) u80 80),(R u1 Z42 1)⟩,⟨Z776,(R (R Z4668 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1554 29),Z5460,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z6346 u16 16) u64 64) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z259,Z3665,Z7673,Z259⟩,⟨Z1111,Z4843,Z1111,Z1111⟩,⟨(R u100 Z1849 100),Z5656,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u49 Z2576 49),Z6560,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z386,Z3854,Z386,Z386⟩,⟨(R u20 Z1206 20),Z5059,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u103 Z2066 103),Z5998,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2840,Z6793,Z2840,Z2840⟩⟩,⟨⟨Z543,(R Z4220 u102 102),Z543,Z543⟩,⟨(R Z1383 u28 28),(R (R Z5220 u62 62) u126 126),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u124 Z2271 124),Z6182,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u63 Z3017 63),(R (R Z7189 u16 16) u80 80),(R u63 Z3017 63),(R u63 Z3017 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3463,(R (R Z7471 u16 16) u80 80),(R u1 Z89 1)⟩,⟨(R Z930 u84 84),Z4736,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R Z1604 u127 127),Z5521,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2483 u80 80),Z6412,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z294,Z3724,(R Z7836 u64 64),Z294⟩,⟨Z1137,Z4894,Z1137,Z1137⟩,⟨(R u100 Z1867 100),(R (R Z5703 u62 62) u126 126),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u113 Z2615 113),Z6604,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3978,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1229,Z5098,Z1229,Z1229⟩,⟨Z2150,Z6030,Z2150,Z2150⟩,⟨Z2871,Z6887,Z2871,Z2871⟩⟩,⟨⟨Z563,Z4345,Z563,Z563⟩,⟨(R u92 Z1442 92),Z5251,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u124 Z2287 124),(R (R Z6234 u16 16) u80 80),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3092 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,Z7494,(R u65 Z126 65)⟩,⟨(R Z985 u84 84),Z4764,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5566,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R Z6446 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z331,Z3762,Z331,Z331⟩,⟨Z1164,(R (R Z4964 u62 62) u126 126),Z1164,Z1164⟩,⟨Z1937,(R Z5796 u102 102),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6642,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z489,Z4068,Z489,Z489⟩,⟨(R u29 Z1255 29),Z5127,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2188,Z6072,Z2188,Z2188⟩,⟨Z2887,(R Z6970 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4463 u62 62) u126 126),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u29 Z1477 29),(R (R Z5296 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2319 109),Z6284,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3310,(R (R Z7403 u16 16) u80 80),Z3310,Z3310⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3320,(R (R Z7408 u16 16) u80 80),(R u1 Z5 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4506 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1487 93),(R (R Z5305 u62 62) u126 126),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2324 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z139,Z3572,Z7506,Z139⟩,⟨(R u20 Z993 20),Z4772,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1712,Z5577,Z1712,Z1712⟩,⟨(R u113 Z2516 113),Z6460,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z340,Z3773,Z340,Z340⟩,⟨Z1172,Z4975,Z1172,Z1172⟩,⟨(R u103 Z2006 103),(R (R (R Z5809 u62 62) u102 102) u126 126),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2753,Z6656,Z2753,Z2753⟩⟩,⟨⟨Z497,Z4094,Z497,Z497⟩,⟨(R u93 Z1281 93),(R Z5139 u102 102),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2198,Z6084,Z2198,Z2198⟩,⟨Z2892,(R (R Z7053 u16 16) u80 80),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3355,(R (R Z7427 u16 16) u80 80),(R u65 Z30 65)⟩,⟨Z722,(R Z4600 u102 102),Z722,Z722⟩,⟨(R u29 Z1503 29),(R (R Z5441 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),(R (R Z6324 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,Z7607,(R u65 Z221 65)⟩,⟨(R u29 Z1057 29),Z4815,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u103 (R u100 Z1796 100) 103),(R Z5621 u102 102),(R u103 (R u100 Z1796 100) 103),(R u103 (R u100 Z1796 100) 103)⟩,⟨(R u113 Z2549 113),Z6538,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z366,Z3824,Z366,Z366⟩,⟨Z1195,Z5036,Z1195,Z1195⟩,⟨Z2045,(R (R Z5970 u16 16) u80 80),Z2045,Z2045⟩,⟨(R u63 Z2802 63),(R (R Z6764 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z518,Z4165,Z518,Z518⟩,⟨(R u92 Z1347 92),Z5183,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2242,Z6146,Z2242,Z2242⟩,⟨(R u124 Z2975 124),Z7088,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3432,(R (R Z7459 u16 16) u80 80),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4687 u62 62) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5477 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2457 u16 16),Z6366,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z265,Z3689,(R Z7687 u64 64),Z265⟩,⟨Z1119,Z4855,Z1119,Z1119⟩,⟨(R u100 Z1856 100),(R Z5674 u102 102),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u49 Z2587 49),Z6572,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z398,Z3866,Z398,Z398⟩,⟨Z1211,Z5067,Z1211,Z1211⟩,⟨Z2083,Z6008,Z2083,Z2083⟩,⟨Z2847,(R Z6805 u64 64),Z2847,Z2847⟩⟩,⟨⟨Z550,Z4240,Z550,Z550⟩,⟨(R u92 Z1391 92),Z5231,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6200,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨(R u124 Z3035 124),(R (R Z7197 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3493,(R (R Z7477 u16 16) u80 80),(R u1 Z100 1)⟩,⟨Z936,Z4745,Z936,Z936⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z5530 u62 62) u126 126),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),Z6422,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z299 u102 102),Z3732,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1142,Z4917,Z1142,Z1142⟩,⟨(R u45 Z1879 45),(R (R (R Z5723 u62 62) u102 102) u126 126),(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R Z2649 u36 36) u60 60),Z6614,(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩⟩,⟨⟨Z466,(R Z4014 u102 102),Z466,Z466⟩,⟨Z1237,Z5108,Z1237,Z1237⟩,⟨Z2159,(R (R Z6044 u16 16) u80 80),Z2159,Z2159⟩,⟨Z2876,(R (R Z6936 u16 16) u80 80),Z2876,Z2876⟩⟩,⟨⟨Z574,(R (R Z4364 u62 62) u126 126),Z574,Z574⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5261,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u45 Z2301 45),Z6248,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 (R u92 Z3098 92) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3325,(R (R Z7413 u16 16) u80 80),(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R Z4519 u102 102),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R Z5422 u102 102),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2329,(R (R Z6302 u16 16) u80 80),Z2329,Z2329⟩⟩,⟨⟨Z172,Z3591,(R Z7538 u64 64),Z172⟩,⟨(R u20 Z1001 20),Z4780,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1736 u36 36),(R Z5589 u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2521 113),Z6468,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3795,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1178,(R (R Z4989 u62 62) u126 126),Z1178,Z1178⟩,⟨(R u103 Z2015 103),(R (R Z5845 u62 62) u126 126),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2758 u62 62),Z6666,(R Z2758 u62 62),(R Z2758 u62 62)⟩⟩,⟨⟨Z502,(R (R Z4113 u62 62) u126 126),Z502,Z502⟩,⟨(R u93 Z1293 93),(R (R Z5146 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2211,Z6094,Z2211,Z2211⟩,⟨(R u113 Z2927 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨Z35,Z3385,(R (R Z7432 u16 16) u80 80),Z35⟩,⟨(R Z747 u16 16),(R (R (R Z4615 u62 62) u102 102) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1527 93),Z5448,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2395 45),(R (R Z6332 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3641,(R Z7626 u64 64),(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R Z4824 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u100 Z1800 100),(R (R Z5636 u62 62) u126 126),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2554 113),Z6546,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z377 u16 16),Z3829,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1199,Z5042,Z1199,Z1199⟩,⟨(R (R Z2053 u36 36) u39 39),Z5980,(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨Z2817,(R (R Z6781 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z525,(R (R Z4184 u62 62) u126 126),Z525,Z525⟩,⟨Z1358,Z5209,Z1358,Z1358⟩,⟨Z2255,Z6156,Z2255,Z2255⟩,⟨(R u124 Z2988 124),(R Z7094 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3452,(R (R Z7463 u16 16) u80 80),(R u65 Z67 65)⟩,⟨Z883,(R (R Z4704 u62 62) u126 126),Z883,Z883⟩,⟨(R u63 (R u29 Z1569 29) 63),(R (R Z5492 u62 62) u126 126),(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6382,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z275,Z3707,(R Z7802 u64 64),Z275⟩,⟨Z1127,(R Z4871 u102 102),Z1127,Z1127⟩,⟨(R u100 Z1860 100),Z5687,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2602 113),Z6584,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z403 u80 80),Z3881,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1215,Z5088,Z1215,Z1215⟩,⟨(R u109 Z2115 109),Z6016,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2856,(R Z6817 u64 64),Z2856,Z2856⟩⟩,⟨⟨Z556,Z4314,Z556,Z556⟩,⟨Z1400,(R Z5238 u102 102),Z1400,Z1400⟩,⟨(R u124 Z2280 124),Z6210,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨(R u124 Z3083 124),Z7205,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3505,(R (R (R Z7482 u16 16) u64 64) u80 80),(R u1 Z104 1)⟩,⟨(R u20 Z944 20),Z4753,(R u20 Z944 20),(R u20 Z944 20)⟩,⟨(R u92 Z1639 92),Z5537,(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R u49 Z2496 49),Z6430,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z314,Z3739,Z314,Z314⟩,⟨Z1146,(R Z4928 u102 102),Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5736 u62 62) u126 126),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 (R u100 Z2668 100) 124),Z6624,(R u124 (R u100 Z2668 100) 124),(R u124 (R u100 Z2668 100) 124)⟩⟩,⟨⟨Z475,Z4036,Z475,Z475⟩,⟨Z1247,Z5115,Z1247,Z1247⟩,⟨Z2179,Z6054,Z2179,Z2179⟩,⟨Z2880,(R (R Z6940 u16 16) u80 80),Z2880,Z2880⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4400,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u29 Z1468 29),(R Z5278 u102 102),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R u45 Z2312 45) u61 61),Z6264,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7338,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3333,(R (R Z7418 u16 16) u80 80),(R u65 Z22 65)⟩,⟨(R Z695 u16 16),Z4532,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1495 93),Z5427,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2334 45),(R (R Z6312 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u100 Z180 100),Z3614,(R Z7556 u64 64),(R u100 Z180 100)⟩,⟨(R (R u20 Z1010 20) u28 28),Z4801,(R (R u20 Z1010 20) u28 28),(R (R u20 Z1010 20) u28 28)⟩,⟨(R u100 Z1754 100),(R Z5599 u102 102),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u49 Z2525 49),Z6476,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3811,Z353,Z353⟩,⟨Z1182,(R Z5003 u102 102),Z1182,Z1182⟩,⟨(R u103 Z2024 103),(R (R Z5864 u62 62) u126 126),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R (R Z2781 u102 102) u126 126),Z6680,(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z506,Z4123,Z506,Z506⟩,⟨Z1315,(R Z5161 u102 102),Z1315,Z1315⟩,⟨Z2231,(R (R Z6110 u16 16) u80 80),Z2231,Z2231⟩,⟨Z2942,(R (R Z7076 u16 16) u80 80),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3395,(R (R Z7446 u16 16) u80 80),(R u1 Z39 1)⟩,⟨(R Z772 u80 80),Z4660,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1532 93),Z5457,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2412 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z250,Z3647,Z7663,Z250⟩,⟨Z1096,Z4838,Z1096,Z1096⟩,⟨(R u100 Z1846 100),(R (R Z5645 u62 62) u126 126),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2558 113),Z6554,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z382,Z3848,Z382,Z382⟩,⟨Z1203,(R (R Z5049 u62 62) u126 126),Z1203,Z1203⟩,⟨(R u103 (R u100 Z2063 100) 103),Z5992,(R u103 (R u100 Z2063 100) 103),(R u103 (R u100 Z2063 100) 103)⟩,⟨(R u103 Z2829 103),(R (R Z6788 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,Z4210,Z539,Z539⟩,⟨Z1380,Z5216,Z1380,Z1380⟩,⟨(R (R Z2268 u36 36) u60 60),Z6172,(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,⟨(R u63 Z3011 63),(R (R Z7173 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3458,(R (R (R Z7467 u16 16) u64 64) u80 80),(R u65 Z71 65)⟩,⟨Z926,(R (R Z4716 u62 62) u126 126),Z926,Z926⟩,⟨(R u93 Z1590 93),(R (R Z5501 u62 62) u126 126),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2473,Z6402,Z2473,Z2473⟩⟩,⟨⟨Z285,Z3718,Z7808,Z285⟩,⟨Z1133,(R (R Z4887 u62 62) u126 126),Z1133,Z1133⟩,⟨(R u100 Z1864 100),(R (R Z5696 u62 62) u126 126),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u113 Z2612 113),Z6596,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3885,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u20 Z1219 20),(R Z5093 u102 102),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R u109 Z2128 109),Z6024,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2868,(R Z6873 u64 64),Z2868,Z2868⟩⟩,⟨⟨Z560,(R Z4334 u102 102),Z560,Z560⟩,⟨Z1406,(R (R Z5245 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u124 Z2284 124),Z6224,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u124 (R u92 Z3088 92) 124),(R (R Z7294 u16 16) u80 80),(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3528,(R (R (R Z7487 u16 16) u64 64) u80 80),(R u65 Z117 65)⟩,⟨Z981,(R Z4759 u102 102),Z981,Z981⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5553 u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2507 113),Z6438,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z325 u39 39),Z3759,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1154,(R Z4957 u102 102),Z1154,Z1154⟩,⟨Z1931,Z5743,Z1931,Z1931⟩,⟨(R u49 Z2694 49),Z6636,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z483,Z4050,Z483,Z483⟩,⟨Z1251,Z5122,Z1251,Z1251⟩,⟨Z2185,Z6066,Z2185,Z2185⟩,⟨Z2884,Z6949,Z2884,Z2884⟩⟩,⟨⟨Z595,(R Z4434 u102 102),Z595,Z595⟩,⟨(R u29 Z1473 29),(R (R (R Z5283 u62 62) u102 102) u126 126),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2316 109),Z6276,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3307 124),(R (R Z7399 u16 16) u80 80),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3347,(R (R (R Z7422 u16 16) u64 64) u80 80),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),(R Z4593 u102 102),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1499 93),(R Z5434 u102 102),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2359 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z194,Z3618,Z7571,Z194⟩,⟨Z1042,Z4807,Z1042,Z1042⟩,⟨(R (R Z1787 u36 36) u39 39),(R (R Z5606 u62 62) u126 126),(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R u49 Z2529 49),(R Z6490 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z359,Z3818,Z359,Z359⟩,⟨Z1191,(R (R Z5010 u62 62) u126 126),Z1191,Z1191⟩,⟨(R u103 Z2028 103),Z5960,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z6708 u64 64),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z510,Z4143,Z510,Z510⟩,⟨(R u92 Z1335 92),Z5174,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2238,Z6122,Z2238,Z2238⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R (R Z7081 u16 16) u64 64) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3417,(R (R Z7451 u16 16) u80 80),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4675,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1555 29),(R (R Z5462 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R (R Z6348 u16 16) u64 64) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z261,Z3668,Z7674,Z261⟩,⟨Z1114,(R (R Z4847 u62 62) u126 126),Z1114,Z1114⟩,⟨(R u100 Z1850 100),Z5657,(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R u49 Z2577 49),Z6562,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z389,Z3855,Z389,Z389⟩,⟨(R u20 Z1207 20),Z5061,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u100 Z2073 100),Z6000,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2841,Z6794,Z2841,Z2841⟩⟩,⟨⟨Z544,Z4227,Z544,Z544⟩,⟨Z1386,Z5224,Z1386,Z1386⟩,⟨Z2272,Z6184,Z2272,Z2272⟩,⟨(R u63 Z3018 63),(R (R Z7190 u16 16) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3464,(R (R Z7472 u16 16) u80 80),(R u1 Z90 1)⟩,⟨(R Z931 u84 84),Z4739,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,(R Z5523 u102 102),Z1606,Z1606⟩,⟨(R Z2484 u80 80),Z6414,(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨(R Z295 u102 102),Z3725,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1138,(R (R Z4896 u62 62) u126 126),Z1138,Z1138⟩,⟨(R u100 Z1868 100),(R Z5718 u102 102),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u113 Z2616 113),Z6606,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1230,(R (R Z5100 u62 62) u126 126),Z1230,Z1230⟩,⟨Z2151,Z6032,Z2151,Z2151⟩,⟨Z2872,Z6903,Z2872,Z2872⟩⟩,⟨⟨Z564,Z4354,Z564,Z564⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5253,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6238,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R (R Z7301 u16 16) u80 80),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3540,Z7496,(R u65 Z127 65)⟩,⟨(R Z986 u84 84),(R (R Z4766 u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5568,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3763,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1167,Z4967,Z1167,Z1167⟩,⟨Z1940,(R Z5798 u102 102),Z1940,Z1940⟩,⟨Z2731,Z6644,Z2731,Z2731⟩⟩,⟨⟨Z491,Z4070,Z491,Z491⟩,⟨(R u29 Z1260 29),(R Z5129 u102 102),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2189,Z6074,Z2189,Z2189⟩,⟨Z2888,Z7011,Z2888,Z2888⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4464 u62 62) u126 126),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R (R u29 Z1483 29) u61 61),Z5298,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2320 109),Z6286,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7404 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3321,(R (R Z7409 u16 16) u80 80),(R u1 Z10 1)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R Z4507 u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5308 u62 62) u126 126),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2325 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z141,Z3574,Z7526,Z141⟩,⟨(R u20 Z995 20),Z4773,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1733 u36 36),(R (R Z5579 u62 62) u126 126),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2517 113),Z6462,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3774,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1173,(R (R Z4977 u62 62) u126 126),Z1173,Z1173⟩,⟨(R u103 Z2009 103),(R (R (R Z5812 u62 62) u102 102) u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R Z2755 u62 62),Z6658,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z498,Z4096,Z498,Z498⟩,⟨(R u93 Z1286 93),Z5141,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2199,Z6086,Z2199,Z2199⟩,⟨(R u49 Z2895 49),Z7054,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3359,(R (R Z7428 u16 16) u80 80),(R u65 Z31 65)⟩,⟨Z724,(R Z4601 u102 102),Z724,Z724⟩,⟨(R u29 Z1505 29),Z5443,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z6326 u16 16) u80 80),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨(R u65 Z226 65),Z3635,(R Z7611 u64 64),(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R Z4817 u102 102),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 (R u100 Z1797 100) 103),(R (R (R Z5623 u62 62) u102 102) u126 126),(R u103 (R u100 Z1797 100) 103),(R u103 (R u100 Z1797 100) 103)⟩,⟨(R u113 Z2551 113),Z6540,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,Z3825,Z369,Z369⟩,⟨Z1196,Z5037,Z1196,Z1196⟩,⟨Z2046,(R (R Z5972 u16 16) u80 80),Z2046,Z2046⟩,⟨(R u63 Z2805 63),Z6774,(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z519,Z4176,Z519,Z519⟩,⟨(R u92 Z1348 92),(R (R Z5185 u62 62) u126 126),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2243,Z6148,Z2243,Z2243⟩,⟨(R u124 Z2976 124),Z7089,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R (R (R Z7460 u16 16) u64 64) u80 80),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4688 u62 62) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R (R Z5479 u62 62) u102 102) u126 126),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6368,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z266,Z3690,(R Z7762 u64 64),Z266⟩,⟨Z1121,(R (R Z4857 u62 62) u126 126),Z1121,Z1121⟩,⟨(R u100 Z1857 100),(R Z5675 u102 102),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u49 Z2589 49),Z6576,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z400 u80 80),Z3868,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u20 Z1212 20),Z5068,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u45 Z2084 45),Z6010,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2850,Z6806,Z2850,Z2850⟩⟩,⟨⟨Z551,(R (R Z4246 u62 62) u126 126),Z551,Z551⟩,⟨(R u92 Z1394 92),(R (R Z5233 u62 62) u126 126),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u100 Z2277 100),Z6204,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R Z3051 u127 127),(R (R Z7199 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3495,(R (R (R Z7478 u16 16) u64 64) u80 80),(R u1 Z101 1)⟩,⟨(R u20 Z941 20),Z4747,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5533 u102 102),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u49 Z2491 49),Z6424,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z300,Z3733,Z300,Z300⟩,⟨Z1143,(R (R Z4919 u62 62) u126 126),Z1143,Z1143⟩,⟨(R u45 Z1880 45),Z5732,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u124 Z2659 124),Z6616,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z470,(R Z4016 u102 102),Z470,Z470⟩,⟨Z1241,Z5109,Z1241,Z1241⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨Z2877,(R (R Z6937 u16 16) u80 80),Z2877,Z2877⟩⟩,⟨⟨Z580,Z4377,Z580,Z580⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5262,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2303 45),Z6254,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3099 124),Z7315,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3326,(R (R Z7415 u16 16) u80 80),(R u65 Z19 65)⟩,⟨(R Z692 u16 16),Z4529,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1492 93),Z5424,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2330 45),(R (R Z6304 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u100 Z174 100),Z3594,Z7546,(R u100 Z174 100)⟩,⟨(R u20 Z1002 20),(R (R Z4782 u62 62) u126 126),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1737,Z5593,Z1737,Z1737⟩,⟨Z2522,Z6470,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z345 103),Z3797,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1179,(R Z4993 u102 102),Z1179,Z1179⟩,⟨(R u103 Z2016 103),(R (R Z5848 u62 62) u126 126),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2760 u62 62),(R Z6672 u64 64),(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨Z503,(R (R Z4114 u62 62) u126 126),Z503,Z503⟩,⟨(R u93 Z1299 93),(R Z5158 u102 102),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2212,(R Z6098 u64 64),Z2212,Z2212⟩,⟨(R u113 Z2933 113),(R (R Z7072 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3390,(R (R (R Z7433 u16 16) u64 64) u80 80),(R u1 Z36 1)⟩,⟨(R Z748 u16 16),(R (R (R Z4616 u62 62) u102 102) u126 126),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1528 93),Z5450,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6334 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨Z244,Z3642,(R Z7659 u64 64),Z244⟩,⟨(R u93 Z1083 93),Z4827,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1808 103),Z5638,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2555 113),Z6548,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z378 u16 16),Z3830,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1200,Z5043,Z1200,Z1200⟩,⟨(R (R Z2055 u36 36) u39 39),Z5982,(R (R Z2055 u36 36) u39 39),(R (R Z2055 u36 36) u39 39)⟩,⟨(R u103 Z2819 103),(R (R Z6785 u16 16) u80 80),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z529,Z4194,Z529,Z529⟩,⟨Z1360,Z5211,Z1360,Z1360⟩,⟨(R (R Z2263 u36 36) u60 60),Z6158,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨Z2992,Z7099,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3454,(R (R Z7464 u16 16) u80 80),(R u65 Z68 65)⟩,⟨(R u20 Z894 20),(R (R Z4713 u62 62) u126 126),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u93 Z1580 93),Z5495,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2466,Z6386,Z2466,Z2466⟩⟩,⟨⟨Z276,Z3708,Z7803,Z276⟩,⟨Z1128,(R Z4872 u102 102),Z1128,Z1128⟩,⟨(R u100 Z1861 100),(R (R Z5691 u62 62) u126 126),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u113 Z2603 113),Z6586,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z404 u80 80),Z3882,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1216,Z5089,Z1216,Z1216⟩,⟨(R u109 Z2116 109),Z6018,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2859,Z6823,Z2859,Z2859⟩⟩,⟨⟨Z557,Z4316,Z557,Z557⟩,⟨Z1401,Z5240,Z1401,Z1401⟩,⟨Z2281,Z6212,Z2281,Z2281⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7209,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩⟩,⟨⟨⟨Z113,Z3506,(R (R Z7484 u16 16) u80 80),Z113⟩,⟨Z962,Z4754,Z962,Z962⟩,⟨(R u92 Z1643 92),Z5538,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R u49 Z2499 49),Z6432,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z317,Z3741,Z317,Z317⟩,⟨Z1147,Z4932,Z1147,Z1147⟩,⟨Z1925,Z5738,Z1925,Z1925⟩,⟨(R u124 (R u100 Z2671 100) 124),(R Z6628 u64 64),(R u124 (R u100 Z2671 100) 124),(R u124 (R u100 Z2671 100) 124)⟩⟩,⟨⟨Z476,(R (R Z4042 u62 62) u126 126),Z476,Z476⟩,⟨(R Z1248 u84 84),(R Z5118 u102 102),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨Z2180,Z6056,Z2180,Z2180⟩,⟨Z2881,(R (R Z6941 u16 16) u80 80),Z2881,Z2881⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (R Z4414 u62 62) u126 126),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u29 Z1469 29),(R Z5279 u102 102),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2313 109),Z6266,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7383,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3335,(R (R Z7419 u16 16) u80 80),(R u65 Z23 65)⟩,⟨Z696,(R (R Z4546 u62 62) u126 126),Z696,Z696⟩,⟨(R u93 Z1496 93),(R (R Z5429 u62 62) u126 126),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2336 45),(R (R Z6313 u16 16) u80 80),(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u100 Z182 100),Z3615,(R Z7560 u64 64),(R u100 Z182 100)⟩,⟨(R (R u20 Z1011 20) u28 28),Z4802,(R (R u20 Z1011 20) u28 28),(R (R u20 Z1011 20) u28 28)⟩,⟨(R Z1763 u102 102),Z5602,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2526 49),Z6480,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3813,Z354,Z354⟩,⟨Z1183,Z5005,Z1183,Z1183⟩,⟨(R u103 Z2025 103),Z5954,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R Z2782 u126 126),(R Z6688 u64 64),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z507,Z4124,Z507,Z507⟩,⟨Z1327,(R (R (R Z5163 u62 62) u102 102) u126 126),Z1327,Z1327⟩,⟨Z2235,Z6114,Z2235,Z2235⟩,⟨Z2946,(R (R Z7077 u16 16) u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3397,(R (R Z7447 u16 16) u80 80),(R u1 Z40 1)⟩,⟨(R Z773 u80 80),(R (R Z4666 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1534 93),Z5458,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6342 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z255,Z3649,Z7667,Z255⟩,⟨Z1107,(R Z4840 u102 102),Z1107,Z1107⟩,⟨(R u100 Z1847 100),(R (R Z5648 u62 62) u126 126),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2574,Z6556,Z2574,Z2574⟩⟩,⟨⟨Z383,Z3849,Z383,Z383⟩,⟨Z1204,(R (R Z5052 u62 62) u126 126),Z1204,Z1204⟩,⟨(R u103 Z2064 103),Z5994,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u103 Z2832 103),(R (R Z6791 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z541,Z4211,Z541,Z541⟩,⟨(R Z1381 u28 28),Z5217,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2269,(R (R Z6174 u16 16) u80 80),Z2269,Z2269⟩,⟨(R u63 Z3012 63),Z7183,(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨Z87,Z3460,(R (R Z7468 u16 16) u80 80),Z87⟩,⟨Z927,Z4733,Z927,Z927⟩,⟨(R u93 Z1591 93),(R (R Z5504 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2475,Z6404,Z2475,Z2475⟩⟩,⟨⟨Z287,Z3719,(R Z7811 u64 64),Z287⟩,⟨Z1134,Z4890,Z1134,Z1134⟩,⟨(R u100 Z1865 100),Z5698,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u113 Z2613 113),(R Z6597 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3886,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1220 20),Z5095,(R u20 Z1220 20),(R u20 Z1220 20)⟩,⟨Z2133,(R Z6026 u64 64),Z2133,Z2133⟩,⟨Z2869,(R Z6877 u64 64),Z2869,Z2869⟩⟩,⟨⟨Z561,(R Z4336 u102 102),Z561,Z561⟩,⟨Z1412,Z5247,Z1412,Z1412⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6226,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨(R u124 Z3089 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3531,(R (R (R Z7488 u16 16) u64 64) u80 80),(R u65 Z118 65)⟩,⟨(R Z983 u84 84),Z4761,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5555 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨Z1155,Z4959,Z1155,Z1155⟩,⟨Z1934,(R (R Z5745 u62 62) u126 126),Z1934,Z1934⟩,⟨(R u113 Z2708 113),Z6638,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z486,Z4054,Z486,Z486⟩,⟨(R Z1252 u84 84),Z5123,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2186,Z6068,Z2186,Z2186⟩,⟨Z2885,Z6953,Z2885,Z2885⟩⟩,⟨⟨(R u92 Z599 92),Z4442,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u29 Z1474 29),Z5292,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z6278,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3308 124),(R (R Z7401 u16 16) u80 80),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3351,(R (R Z7424 u16 16) u80 80),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),(R Z4594 u102 102),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1500,Z5436,Z1500,Z1500⟩,⟨(R u109 Z2362 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3619,Z7572,(R u1 Z195 1)⟩,⟨(R u29 Z1044 29),Z4809,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5618 u102 102),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R u49 Z2530 49),(R Z6492 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z360,Z3820,Z360,Z360⟩,⟨Z1192,(R Z5023 u102 102),Z1192,Z1192⟩,⟨(R u103 Z2029 103),Z5962,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z6716 u16 16) u80 80),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z511,Z4146,Z511,Z511⟩,⟨(R u92 Z1336 92),(R (R Z5176 u62 62) u126 126),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2239,Z6130,Z2239,Z2239⟩,⟨(R Z2970 u60 60),Z7082,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3422,(R (R (R Z7452 u16 16) u64 64) u80 80),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4680,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1556 29),(R Z5474 u102 102),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2440,Z6350,Z2440,Z2440⟩⟩,⟨⟨Z262,Z3672,Z7678,Z262⟩,⟨Z1116,(R Z4850 u102 102),Z1116,Z1116⟩,⟨(R u100 Z1851 100),Z5659,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u49 Z2578 49),Z6564,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z391,Z3856,Z391,Z391⟩,⟨(R u20 Z1208 20),Z5062,(R u20 Z1208 20),(R u20 Z1208 20)⟩,⟨(R u100 Z2074 100),Z6002,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2843,Z6799,Z2843,Z2843⟩⟩,⟨⟨Z545,Z4229,Z545,Z545⟩,⟨(R u92 Z1388 92),(R Z5226 u102 102),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u100 Z2273 100),Z6186,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R Z3023 u60 60),(R (R Z7192 u16 16) u80 80),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3465,(R (R (R Z7473 u16 16) u64 64) u80 80),(R u1 Z91 1)⟩,⟨(R Z932 u84 84),Z4740,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R (R Z1627 u16 16) u28 28),Z5525,(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,⟨(R Z2485 u80 80),Z6416,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨(R Z296 u102 102),Z3726,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1139,(R (R Z4899 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u100 Z1869 100),(R Z5719 u102 102),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u113 Z2617 113),Z6608,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z455,Z3984,Z455,Z455⟩,⟨Z1231,Z5103,Z1231,Z1231⟩,⟨Z2152,Z6034,Z2152,Z2152⟩,⟨Z2873,(R (R Z6932 u16 16) u80 80),Z2873,Z2873⟩⟩,⟨⟨Z565,Z4356,Z565,Z565⟩,⟨(R u92 Z1445 92),Z5254,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u45 Z2297 45),Z6242,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R u92 Z3094 92) 124),(R (R Z7302 u16 16) u80 80),(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,(R Z7500 u64 64),(R u65 Z128 65)⟩,⟨Z988,Z4769,Z988,Z988⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5570 u62 62) u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z334,Z3764,Z334,Z334⟩,⟨Z1169,Z4968,Z1169,Z1169⟩,⟨Z1943,(R (R (R Z5800 u62 62) u102 102) u126 126),Z1943,Z1943⟩,⟨Z2734,Z6648,Z2734,Z2734⟩⟩,⟨⟨Z492,Z4080,Z492,Z492⟩,⟨(R u29 Z1261 29),Z5131,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2192,Z6078,Z2192,Z2192⟩,⟨Z2889,(R Z7026 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z613 u80 80),Z4470,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1484 93),Z5299,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z6288,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3317,(R (R Z7405 u16 16) u80 80),Z3317,Z3317⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34062 ok34062)
