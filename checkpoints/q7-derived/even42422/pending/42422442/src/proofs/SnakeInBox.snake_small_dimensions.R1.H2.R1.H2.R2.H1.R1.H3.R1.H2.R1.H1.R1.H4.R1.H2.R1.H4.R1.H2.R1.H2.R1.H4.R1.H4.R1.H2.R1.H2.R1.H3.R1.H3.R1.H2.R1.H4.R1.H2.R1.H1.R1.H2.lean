import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s38959 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 3195173) (lf 118761215655956) (lf 548871)) (node (lf 33538124849165) (lf 954868685058244672) (lf 33538124849165) (lf 33538124849165)) (node (lf 1035945575395639430) (lf 9150395804158429397038) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040911015) (lf 698139315498287116) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3359055) (lf 1107999868549251108) (lf 1138699)) (node (lf 12953460911) (lf 1008922871206674499) (lf 12953460911) (lf 12953460911)) (node (lf 16309182611) (lf 7896071253637961613364) (lf 16309182611) (lf 16309182611)) (node (lf 132507192090799) (lf 1099005862830047336) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 83418980840616371454885892) (lf 774708756574732316) (lf 118761216049220) (lf 83418980840616371454885892)) (node (lf 135801968320663) (lf 8855247889082935050268) (lf 135801968320663) (lf 135801968320663)) (node (lf 123159866687700) (lf 963870381587415094) (lf 123159866687700) (lf 123159866687700)) (node (lf 136905641074869) (lf 972855594232954892) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1351717) (lf 954858784151855150) (lf 1351717) (lf 1351717)) (node (lf 16980123837) (lf 7896017206044386557996) (lf 16980123837) (lf 16980123837)) (node (lf 15101305041) (lf 1008923970718318664) (lf 15101305041) (lf 15101305041)) (node (lf 8389566573) (lf 936838891976294414) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 7158066364012550996100) (lf 3408175) (lf 6789194535126662774806) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 112155286896707) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1679437) (lf 8265006131814288850990) (lf 1679437) (lf 1679437)) (node (lf 16712016101) (lf 114359612325902) (lf 16712016101) (lf 16712016101))) (node (node (lf 81000834017453136196747268) (lf 3440987) (lf 1062963872409681958) (lf 81000834017453136196747268)) (node (lf 16308920467) (lf 1080987066810892384) (lf 16308920467) (lf 16308920467)) (node (lf 134704470319253) (lf 8265060178308352278580) (lf 134704470319253) (lf 134704470319253)) (node (lf 7584194609) (lf 8781316786604770230280) (lf 7584194609) (lf 7584194609))) (node (node (lf 5838921751) (lf 954848888547205148) (lf 1107999870830952518) (lf 5838921751)) (node (lf 8120639541) (lf 9150449837458353291292) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 9298239977124063477814) (lf 1810643) (lf 1810643)) (node (lf 13798705064518622167094) (lf 9002749775282748817420) (lf 13798705064518622167094) (lf 13798705064518622167094))) (node (node (lf 12282355879) (lf 819754092724666420) (lf 12282355879) (lf 12282355879)) (node (lf 12953575599) (lf 864785691690139692) (lf 12953575599) (lf 12953575599)) (node (lf 1925351) (lf 9150539935839179931724) (lf 1925351) (lf 1925351)) (node (lf 8389599297) (lf 936849887092736014) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 10000375941) (lf 3359035) (lf 1044949472826425366) (lf 10000375941)) (node (lf 97318524510375) (lf 138551552344136) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306960629957) (lf 9150503890549486485550) (lf 130306960629957) (lf 130306960629957)) (node (lf 110016824881924623630630988) (lf 1044920335768289302) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 647183) (lf 3342697) (lf 118761215885360) (lf 647183)) (node (lf 101716973625493) (lf 1135043453861691459) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426780905495) (lf 9150548929844295155764) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085498367650955440) (lf 972874285662470152) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 153935386165256) (lf 94562832187427) (lf 1099008065410072684) (lf 153935386165256)) (node (lf 499755) (lf 9298077833243826683932) (lf 499755) (lf 499755)) (node (lf 8389369941) (lf 963875879145553984) (lf 8389369941) (lf 8389369941)) (node (lf 9150697582724241866934) (lf 7305793435686459179020) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 15637733513) (lf 1116999922052169780) (lf 15637733513) (lf 15637733513)) (node (lf 581699) (lf 8265060173910305767468) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1080981565829988430) (lf 7315693605) (lf 7315693605)) (node (lf 3449251) (lf 1044953870336065550) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9597689991) (lf 3162439) (lf 8560081973902582349860) (lf 9597689991)) (node (lf 8781505959233624260750) (lf 116553870327875) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12322920488879339945998) (lf 8855446057362144362542) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 132507057627309) (lf 1071953478740197424) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 149536802717704) (lf 3424633) (lf 972886383511781432) (lf 149536802717704)) (node (lf 65424633159703) (lf 783712101901647900) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116164807) (lf 9298023804341949300790) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727597867061) (lf 1098992667415445512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 157236471185422) (lf 1116999921515298860) (lf 157236471185422) (lf 157236471185422)) (node (lf 1400987) (lf 6641611587432091074604) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 9150666030031676768320) (lf 6510338135) (lf 6510338135)) (node (lf 136905775456473) (lf 9003074034455920082956) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1044936280432214152) (lf 1080971125167358006) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 117111747289221) (lf 9298122878036193493036) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449944167) (lf 9150593984532266614870) (lf 7449944167) (lf 7449944167)) (node (lf 3424537) (lf 972867689397911572) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204357) (lf 3326245) (lf 1107999867475509268) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 1008911880586788928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259986953) (lf 7527091332868290822190) (lf 57729259986953) (lf 57729259986953)) (node (lf 9076870068535266164902) (lf 118757658820620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 3375445) (lf 9076861023945032040484) (lf 11476770955)) (node (lf 16174686381) (lf 1117009263874179139) (lf 16174686381) (lf 16174686381)) (node (lf 51132995510293) (lf 9298023803242437673012) (lf 51132995510293) (lf 51132995510293)) (node (lf 16040943791) (lf 972854494452875272) (lf 16040943791) (lf 16040943791))) (node (node (lf 117110136348821) (lf 819744752848519196) (lf 1098992671441977412) (lf 117110136348821)) (node (lf 9076626847213796245654) (lf 7527091322972686172188) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354476007636) (lf 1135007169977630774) (lf 136354476007636) (lf 136354476007636)) (node (lf 134705544077493) (lf 6493920523659648335884) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 88255274414894044026257412) (lf 1008901984982138926) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12684992669) (lf 9297969755648862617644) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 1117015860944044104) (lf 942181) (lf 942181)) (node (lf 139104597278908) (lf 972868788506902542) (lf 139104597278908) (lf 139104597278908)))) (node (node (node (lf 2483101701) (lf 3178801) (lf 9002803823975835500566) (lf 2483101701)) (node (lf 26941189349415) (lf 116559171977288) (lf 26941189349415) (lf 26941189349415)) (node (lf 12249124504285601153036) (lf 918829986596061230) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7449976939) (lf 698140415546802196) (lf 7449976939) (lf 7449976939))) (node (node (lf 95118293049477) (lf 3375457) (lf 1044953871946678310) (lf 95118293049477)) (node (lf 31339638464533) (lf 1117015860944044099) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311307415701) (lf 954862082686828596) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 972859992011096072) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117657878806662) (lf 1080953531236483100) (lf 1108004268877463622) (lf 117657878806662)) (node (lf 12416639157) (lf 954848888547246108) (lf 12416639157) (lf 12416639157)) (node (lf 1827019) (lf 954868679756546112) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 8707610877302113878028) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 15503646887) (lf 918833290969448500) (lf 15503646887) (lf 15503646887)) (node (lf 1564847) (lf 9150449846254446313516) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 8855446073854818779212) (lf 1990891) (lf 1990891)) (node (lf 8121098337) (lf 7305793436785970806798) (lf 8121098337) (lf 8121098337)))) (node (node (node (lf 13221666949) (lf 3350935) (lf 1044953870872936470) (lf 13221666949)) (node (lf 105015240155279) (lf 954875276826345539) (lf 105015240155279) (lf 105015240155279)) (node (lf 8117504253868195217548) (lf 1008901980485697582) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623227781164) (lf 891802896575283236) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 9597698182) (lf 3162479) (lf 1098992670099800112) (lf 9597698182)) (node (lf 134702322458773) (lf 6715389547731715719196) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104419007622332438) (lf 9298167918430513791028) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 111830139851395719213236274) (lf 972878683709046792) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1269899) (lf 918828892922937388) (lf 1071984269159415912) (lf 1269899)) (node (lf 1007679) (lf 1116978477548552220) (lf 1007679) (lf 1007679)) (node (lf 8389369885) (lf 1135012667535769664) (lf 8389369885) (lf 8389369885)) (node (lf 66528440393785) (lf 936857583540027404) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 12416491657) (lf 864791188510081078) (lf 12416491657) (lf 12416491657)) (node (lf 1630403) (lf 963864884029276204) (lf 1630403) (lf 1630403)) (node (lf 15906709733) (lf 1117015860944044110) (lf 15906709733) (lf 15906709733)) (node (lf 3383707) (lf 1108004265119367182) (lf 3383707) (lf 3383707)))) (node (node (node (lf 10134610055) (lf 3375433) (lf 936849888569131044) (lf 10134610055)) (node (lf 62125695688749) (lf 123158389325902) (lf 62125695688749) (lf 62125695688749)) (node (lf 15034097868) (lf 9298239972726016966702) (lf 15034097868) (lf 15034097868)) (node (lf 139104127393965) (lf 114362363895876) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 3375485) (lf 1071971072872398904) (lf 10134659219)) (node (lf 135802102669491) (lf 8264925057125391384604) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 1008906378532159542) (lf 135804116066455) (lf 135804116066455)) (node (lf 112434528969722038816768052) (lf 1071975467697684488) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 15101075613) (lf 810743594935025710) (lf 15101075613) (lf 15101075613)) (node (lf 4362575917) (lf 7527055302971760164908) (lf 4362575917) (lf 4362575917)) (node (lf 778327) (lf 1008918473160097864) (lf 778327) (lf 778327)) (node (lf 136905641238713) (lf 9002677718788222386190) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11745468587) (lf 1135007172595253302) (lf 11745468587) (lf 11745468587)) (node (lf 1026937276495052932) (lf 9150666019036560490540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7986864231) (lf 9298276023513268551766) (lf 7986864231) (lf 7986864231)) (node (lf 3391773) (lf 6789194534027151147028) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204359) (lf 3260711) (lf 1108004265522020372) (lf 1204359)) (node (lf 97318390243469) (lf 1080969471201927232) (lf 97318390243469) (lf 97318390243469)) (node (lf 1477237857281687560) (lf 8264961095818015064110) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 13282160193960349040712) (lf 675618017685717006) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13624500363) (lf 3539285) (lf 936849888703348774) (lf 13624500363)) (node (lf 1466419) (lf 1008923977362178134) (lf 1466419) (lf 1466419)) (node (lf 12544308438262509879316) (lf 963869282075738164) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 62129856946281) (lf 972855593964519432) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 954862087519248530) (lf 878307490923020316) (lf 1098997069488488516) (lf 954862087519248530)) (node (lf 35737953558581) (lf 9150404801462079504412) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007709) (lf 8265105215404137693238) (lf 1007709) (lf 1007709)) (node (lf 9150688575524852891828) (lf 6493929530858903093260) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 15369412773) (lf 1080959575597277230) (lf 15369412773) (lf 15369412773)) (node (lf 1564735) (lf 7822239236948668891180) (lf 1564735) (lf 1564735)) (node (lf 876611) (lf 1135043453861691464) (lf 876611) (lf 876611)) (node (lf 16577847487) (lf 7305703364793423233038) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 4630618117) (lf 3424565) (lf 7305793441184017317910) (lf 4630618117)) (node (lf 61026184060943) (lf 117653516124227) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724082829) (lf 1080959575597318190) (lf 114912724082829) (lf 114912724082829)) (node (lf 16040943819) (lf 882790749048438804) (lf 16040943819) (lf 16040943819))) (node (node (lf 774704907278172292) (lf 3514795) (lf 936849889374437424) (lf 774704907278172292)) (node (lf 93089501971846011145191444) (lf 1135030264486920288) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 134704470204565) (lf 1116991671688085556) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507191877809) (lf 936838891573641224) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 1116978477548462108) (lf 129756869296236) (lf 963870385950048390)) (node (lf 16711622839) (lf 1116978477548503068) (lf 16711622839) (lf 16711622839)) (node (lf 1663131) (lf 1116998268757803072) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 936845488911941644) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12416508069) (lf 963869287243235380) (lf 12416508069) (lf 12416508069)) (node (lf 12953575609) (lf 963864884029227052) (lf 12953575609) (lf 12953575609)) (node (lf 1990819) (lf 9298239989218691383372) (lf 1990819) (lf 1990819)) (node (lf 1729450434685173824) (lf 936857583674245134) (lf 1729450434685173824) (lf 1729450434685173824)))) (node (node (node (lf 1543577607) (lf 3473729) (lf 9076861016248450646038) (lf 1543577607)) (node (lf 131403384971407) (lf 1008918479804039244) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898083468) (lf 8265096203806836424750) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 891803996086911014) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 95667109314694) (lf 3482023) (lf 1071975470382039088) (lf 95667109314694)) (node (lf 9002839869819446395028) (lf 774704903049543708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415315) (lf 864791188845625398) (lf 135804250415315) (lf 135804250415315)) (node (lf 16577880275) (lf 972886380290555912) (lf 16577880275) (lf 16577880275))) (node (node (lf 1279072875734867988) (lf 1008900885470511148) (lf 1108015265201700972) (lf 1279072875734867988)) (node (lf 1564861) (lf 9150539909450900865052) (lf 1564861) (lf 1564861)) (node (lf 15101304989) (lf 9298113881832055013440) (lf 15101304989) (lf 15101304989)) (node (lf 8121131113) (lf 118761215590412) (lf 8121131113) (lf 8121131113))) (node (node (lf 15637881009) (lf 100060793167926) (lf 15637881009) (lf 15637881009)) (node (lf 46734412161093) (lf 1135001672419491884) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1135043453861691470) (lf 16443613413) (lf 16443613413)) (node (lf 3440913) (lf 9076861011850404134926) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3490121) (lf 972886382169604132) (lf 13355901063)) (node (lf 4362477613) (lf 136350381572174) (lf 4362477613) (lf 4362477613)) (node (lf 131956429430988) (lf 7896026217641687826484) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368015970476) (lf 118760544624710) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14161207443) (lf 3473789) (lf 1108004267937939512) (lf 14161207443)) (node (lf 135802102669479) (lf 6715425576528734748700) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 918834384776822838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139104664576213) (lf 9003074032256896827400) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1835200) (lf 864786790463569966) (lf 1835200) (lf 1835200)) (node (lf 4094074909) (lf 8855220876281263800364) (lf 4094074909) (lf 4094074909)) (node (lf 1827031) (lf 117653516173384) (lf 1827031) (lf 1827031)) (node (lf 1121531563521933496) (lf 6789077437138304417806) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 15772016811) (lf 105557948653632) (lf 15772016811) (lf 15772016811)) (node (lf 56630687899719) (lf 7084360467899201519662) (lf 56630687899719) (lf 56630687899719)) (node (lf 7986798631) (lf 9298276037806919712880) (lf 7986798631) (lf 7986798631)) (node (lf 3522845) (lf 936849887495389204) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335435) (lf 3391789) (lf 972867689532129302) (lf 1335435)) (node (lf 130303739076749) (lf 1116999922857476160) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181295691) (lf 864786790799114286) (lf 7181295691) (lf 7181295691)) (node (lf 16175145191) (lf 828747553117241358) (lf 16175145191) (lf 16175145191))) (node (node (lf 3020136461) (lf 3473751) (lf 972885282792177702) (lf 3020136461)) (node (lf 12148170899) (lf 1117010363385823299) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 1135006070465953844) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129856913457) (lf 7305577260705321746440) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3691175955) (lf 918823944650850332) (lf 1044949476047650886) (lf 3691175955)) (node (lf 66524816023607) (lf 864776895597117468) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 8855446061760190873654) (lf 680011) (lf 680011)) (node (lf 66528440148023) (lf 6789140486433576091660) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 56628540203047) (lf 1116999921649516590) (lf 56628540203047) (lf 56628540203047)) (node (lf 4228309039) (lf 9150404810258172526636) (lf 4228309039) (lf 4228309039)) (node (lf 1925349) (lf 1135019264605536332) (lf 1925349) (lf 1925349)) (node (lf 15973728446) (lf 8707655914397899292686) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 972886381230080022) (lf 9463472261)) (node (lf 91276186993368266130636814) (lf 131954482479176) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121510062301381) (lf 7822338317239982850094) (lf 121510062301381) (lf 121510062301381)) (node (lf 68727060930637) (lf 882790749182656534) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7527046286980775231620) (lf 3178857) (lf 936856486444302384) (lf 7527046286980775231620)) (node (lf 101716973740197) (lf 1135039058432458864) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 9150539922645040398388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 132506789224625) (lf 936839991085285384) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825377289) (lf 810742501865848876) (lf 1062977069367787624) (lf 3825377289)) (node (lf 16711688377) (lf 7896125283639350624284) (lf 16711688377) (lf 16711688377)) (node (lf 6510321741) (lf 8855355995265201438784) (lf 6510321741) (lf 6510321741)) (node (lf 16577880247) (lf 9002803818478277361676) (lf 16577880247) (lf 16577880247))) (node (node (lf 11879637129) (lf 1080962877555081268) (lf 11879637129) (lf 11879637129)) (node (lf 12953526449) (lf 1135001672419442732) (lf 12953526449) (lf 12953526449)) (node (lf 7852597349) (lf 1080980466318344270) (lf 7852597349) (lf 7852597349)) (node (lf 3195139) (lf 1062963870799069198) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617368583) (lf 3178821) (lf 7231916400593078714404) (lf 2617368583)) (node (lf 8781505959783715651750) (lf 1117004865827602499) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 8265105211006091182126) (lf 52232104501263) (lf 52232104501263)) (node (lf 132507057823949) (lf 891809493645049904) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3288440841) (lf 3252619) (lf 7305793459875714990136) (lf 3288440841)) (node (lf 31339772796967) (lf 8855211860285916020764) (lf 31339772796967) (lf 31339772796967)) (node (lf 122610110881943) (lf 7896071254737473241142) (lf 122610110881943) (lf 122610110881943)) (node (lf 2007157) (lf 118761215557640) (lf 2007157) (lf 2007157))) (node (node (lf 12684861581) (lf 1080958476085649452) (lf 9076897092324469669996) (lf 12684861581)) (node (lf 1564851) (lf 9298122869240100470812) (lf 1564851) (lf 1564851)) (node (lf 16980353229) (lf 9298122889031309770816) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 1044953870201847820) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1044936280432230564) (lf 1008906378532118582) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 97926681079912863791333380) (lf 9298113870836938735660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547813) (lf 9298167936022699835476) (lf 16443547813) (lf 16443547813)) (node (lf 3391763) (lf 8559964871516177481748) (lf 3391763) (lf 3391763)))) (node (node (node (lf 73735) (lf 3440973) (lf 1044949473765949476) (lf 73735)) (node (lf 11216124835161333678124) (lf 138546787237955) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14430150867) (lf 9297978767246163886132) (lf 14430150867) (lf 14430150867)) (node (lf 62129856700463) (lf 129756331991148) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 3557007381) (lf 3178881) (lf 8560181070686570725444) (lf 3557007381)) (node (lf 135801968418967) (lf 810733700068573212) (lf 135801968418967) (lf 135801968418967)) (node (lf 136903762043093) (lf 8855355989767643299894) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104933028053) (lf 6051171644292049518604) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1351843) (lf 95668451000366) (lf 1351843) (lf 1351843)) (node (lf 8389107741) (lf 810742495758942252) (lf 8389107741) (lf 8389107741)) (node (lf 15101321433) (lf 138546787237960) (lf 15101321433) (lf 15101321433)) (node (lf 1024123) (lf 8707538820807587446798) (lf 1024123) (lf 1024123))) (node (node (lf 24741897609229) (lf 918841539252813888) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023044231) (lf 7822230230848925761582) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 828747552714588168) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 972885281584218132) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227941) (lf 1044949472692207636) (lf 77978150488493595035746308)) (node (lf 59926403915789) (lf 954868679756505152) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575395639430) (lf 9297969756748374245422) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 792718755963994124) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 3408207) (lf 1044953871812460580) (lf 1006739467)) (node (lf 16174686383) (lf 1008922877850550356) (lf 16174686383) (lf 16174686383)) (node (lf 8929188018558074372242) (lf 8265006135112823734324) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194343) (lf 1108015261108060268) (lf 16175194343) (lf 16175194343))) (node (node (lf 117108525670547) (lf 774704902311346204) (lf 1044949475913433156) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 9150395794262824747036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454570708) (lf 1008906378532208694) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 139104664461525) (lf 8707502790911056789516) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10773348927599370608674) (lf 963865988708352046) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12685058221) (lf 8264952087519248678956) (lf 12685058221) (lf 12685058221)) (node (lf 15101272273) (lf 1080981565829988424) (lf 15101272273) (lf 15101272273)) (node (lf 114852565098911132447113276) (lf 972867688995258382) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3457327) (lf 936845489583030294) (lf 1089541)) (node (lf 8707709974640019669132) (lf 112163272884296) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 8855301942174068244526) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712081641) (lf 118757658837006) (lf 16712081641) (lf 16712081641))) (node (node (lf 95118293049483) (lf 3473755) (lf 1071971071664439334) (lf 95118293049483)) (node (lf 8929043885775664726162) (lf 1080987063388209219) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134705007239381) (lf 8855355988668131672116) (lf 134705007239381) (lf 134705007239381)) (node (lf 7584161841) (lf 7231799291609604079624) (lf 7584161841) (lf 7584161841))) (node (node (lf 5838659603) (lf 963856087936163868) (lf 1044953874094161990) (lf 5838659603)) (node (lf 8120705081) (lf 9298023790048298139676) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 9298276005921082507318) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 6494001588452941152268) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 11745419399) (lf 864790095440904244) (lf 11745419399) (lf 11745419399)) (node (lf 1581247) (lf 7896071249239915102252) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 8855401037858544992332) (lf 1990887) (lf 1990887)) (node (lf 8389533793) (lf 972878684111699982) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 11074117765) (lf 3391803) (lf 1062963871335940118) (lf 11074117765)) (node (lf 97318524510351) (lf 112161125417036) (lf 97318524510351) (lf 97318524510351)) (node (lf 121509793800333) (lf 9298077843139431333934) (lf 121509793800333) (lf 121509793800333)) (node (lf 110016824881924623630630956) (lf 1098963531296833558) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 5301985295) (lf 3178861) (lf 1044949474571255856) (lf 5301985295)) (node (lf 134702591025317) (lf 1135043458626453624) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104422856248672326) (lf 9298122882434240004148) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1085497268139327664) (lf 8707655911099364409352) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 153935386148872) (lf 94568939323436) (lf 1108015264664830060) (lf 153935386148872)) (node (lf 1007677) (lf 954848888547295260) (lf 1007677) (lf 1007677)) (node (lf 6241820701) (lf 1008911876090347584) (lf 6241820701) (lf 6241820701)) (node (lf 2039929) (lf 936856484028383244) (lf 2039929) (lf 2039929))) (node (node (lf 12416589989) (lf 1135006073083625524) (lf 12416589989) (lf 12416589989)) (node (lf 614467) (lf 8855355984270085161004) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 1117010363385823310) (lf 7852564549) (lf 7852564549)) (node (lf 3482023) (lf 1062968268845580302) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8707655926492527198244) (lf 10134560903)) (node (lf 1450033) (lf 117653516173379) (lf 1450033) (lf 1450033)) (node (lf 12322920488879339913230) (lf 9150593962542034059310) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104127590605) (lf 882806692436803640) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 149536802701320) (lf 3449251) (lf 118761215950904) (lf 149536802701320)) (node (lf 93694038668630720082395158) (lf 7527055294175667142684) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 118211661586583) (lf 918834384642572342) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306044981) (lf 1107999866670202888) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 157236471513110) (lf 1135001675037114412) (lf 157236471513110) (lf 157236471513110)) (node (lf 855787295240175770) (lf 6715398563727063498796) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6510338127) (lf 9298239982621621616704) (lf 6510338127) (lf 6510338127)) (node (lf 136905775456441) (lf 9076861010750892507148) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400875) (lf 1116992774085738550) (lf 1400875) (lf 1400875)) (node (lf 1026937276964839618) (lf 8855446056262632734764) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7986815079) (lf 9298167937122211463254) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 936839991890591764) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 1044953870738718740) (lf 1335429)) (node (lf 97318390292621) (lf 1008911876090257472) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729259970569) (lf 819750794927980590) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1044920335097200652) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 3391829) (lf 936845490656772134) (lf 13624254603)) (node (lf 132504104607917) (lf 1135023662652096579) (lf 132504104607917) (lf 132504104607917)) (node (lf 64327135043605) (lf 918833285130944564) (lf 64327135043605) (lf 64327135043605)) (node (lf 16040911023) (lf 8707493781512778776584) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283269) (lf 819740898585133084) (lf 1107999870696734788) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 819740899323330588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778333) (lf 8855392018564662329398) (lf 778333) (lf 778333)) (node (lf 9298276040563618513108) (lf 6789068428839538032652) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12148121765) (lf 1008901980485607470) (lf 12148121765) (lf 12148121765)) (node (lf 16980091053) (lf 7084369473998944649260) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 1135030259721961544) (lf 827459) (lf 827459)) (node (lf 139104060407996) (lf 8707610878401625505806) (lf 139104060407996) (lf 139104060407996)))) (node (node (node (lf 4630585349) (lf 3244337) (lf 9076590800270807924758) (lf 4630585349)) (node (lf 26941189349391) (lf 116553870278723) (lf 26941189349391) (lf 26941189349391)) (node (lf 100344827939107644646129676) (lf 95662746697774) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040960235) (lf 738671711003901972) (lf 16040960235) (lf 16040960235))) (node (node (lf 112710479093893) (lf 3408225) (lf 1098997067475222566) (lf 112710479093893)) (node (lf 64325255864357) (lf 1117015865977405536) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704738771093) (lf 963869282075787316) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192107185) (lf 6125057697579801018376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 117659959222418) (lf 1080949679992627228) (lf 9003056051943247773766) (lf 117659959222418)) (node (lf 136901614297269) (lf 963856087936204828) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826971) (lf 963875879145504832) (lf 1826971) (lf 1826971)) (node (lf 16712130791) (lf 6789194529629104635916) (lf 16712130791) (lf 16712130791))) (node (node (lf 100617059360903) (lf 98966985883700) (lf 100617059360903) (lf 100617059360903)) (node (lf 1581121) (lf 918828887084433452) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 9150593979034708475980) (lf 1925315) (lf 1925315)) (node (lf 8121098305) (lf 936856484162600974) (lf 8121098305) (lf 8121098305)))) (node (node (node (lf 13221798021) (lf 3375425) (lf 1062968269382451222) (lf 13221798021)) (node (lf 131403519221903) (lf 963882476215304259) (lf 131403519221903) (lf 131403519221903)) (node (lf 8707800064226900869260) (lf 1080959575597367342) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091627) (lf 114360216412196) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 95667109314694) (lf 3285391) (lf 1107999869354557488) (lf 95667109314694)) (node (lf 6936804533563976614036) (lf 7084324429206577840156) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248573974) (lf 9150666023434607001652) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577896691) (lf 936856483759947784) (lf 16577896691) (lf 16577896691))) (node (node (lf 1286173) (lf 918841537910636588) (lf 1099005866923688040) (lf 1286173)) (node (lf 417835) (lf 1134992876326469660) (lf 417835) (lf 417835)) (node (lf 15101305045) (lf 8265096213702441074752) (lf 15101305045) (lf 15101305045)) (node (lf 8121147497) (lf 972886380558991372) (lf 8121147497) (lf 8121147497))) (node (node (lf 15637880997) (lf 107214598111286) (lf 15637880997) (lf 15637880997)) (node (lf 1663171) (lf 1008900880974069804) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 1135030259721961550) (lf 16443580645) (lf 16443580645)) (node (lf 3195149) (lf 8707908115977032499214) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 936856485638996004) (lf 11208351879)) (node (lf 4362477615) (lf 131952334995534) (lf 4362477615) (lf 4362477615)) (node (lf 16107839692) (lf 9298276001523035996206) (lf 16107839692) (lf 16107839692)) (node (lf 9298240007368016167116) (lf 118760410406980) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12013707411) (lf 3391869) (lf 1098992670636671032) (lf 12013707411)) (node (lf 105015777091735) (lf 8855220867485170778140) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1080963973643829302) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 139104933028083) (lf 1098997065461956616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1573020) (lf 819750800632234030) (lf 1573020) (lf 1573020)) (node (lf 4362575901) (lf 783720898397323308) (lf 4362575901) (lf 4362575901)) (node (lf 778319) (lf 1117004865827602504) (lf 778319) (lf 778319)) (node (lf 136905641107641) (lf 6051207674188580175886) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 11611234443) (lf 1135007169977540662) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172895966150788) (lf 9298239971626505338924) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927751) (lf 9150666047623862812768) (lf 7449927751) (lf 7449927751)) (node (lf 3440925) (lf 936845489448812564) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335431) (lf 3309863) (lf 9076861015148939018260) (lf 1335431)) (node (lf 103915728511117) (lf 1080971125838446656) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477237857281671176) (lf 8855256906177794457646) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 13282196222757368004680) (lf 738675560569667598) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 7453250302387237781643) (lf 3359063) (lf 972878685722312742) (lf 7453250302387237781643)) (node (lf 3691421747) (lf 1080981569252753494) (lf 3691421747) (lf 3691421747)) (node (lf 12544308434414017740820) (lf 1008905279020531764) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7584211053) (lf 9002650693891923230728) (lf 7584211053) (lf 7584211053))) (node (node (lf 954862087049461892) (lf 89620667236380) (lf 1108004268743245892) (lf 954862087049461892)) (node (lf 3825655861) (lf 9297978754052024352796) (lf 3825655861) (lf 3825655861)) (node (lf 778323) (lf 8855401025763917086774) (lf 778323) (lf 778323)) (node (lf 9298262528114529304756) (lf 972859992279531532) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 125906229502117) (lf 1080971124630487086) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592311) (lf 7896026213243641315372) (lf 4362592311) (lf 4362592311)) (node (lf 942147) (lf 963882476215320652) (lf 942147) (lf 942147)) (node (lf 16510730462) (lf 936845489046159374) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 2483200005) (lf 3506485) (lf 936856484699471894) (lf 2483200005)) (node (lf 25841409253391) (lf 117660831105096) (lf 25841409253391) (lf 25841409253391)) (node (lf 130305886871749) (lf 1116988373153153070) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943787) (lf 114359612375060) (lf 16040943787) (lf 16040943787))) (node (node (lf 918820095354028164) (lf 3162467) (lf 972878686393401392) (lf 918820095354028164)) (node (lf 93091568025198314593337380) (lf 1117024659922944112) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002018649834406084) (lf 1135006070466002996) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507057856721) (lf 972867688592605192) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1543675913) (lf 1134996726765027356) (lf 130856380924014) (lf 1543675913)) (node (lf 12953526453) (lf 1134992876326420508) (lf 12953526453) (lf 12953526453)) (node (lf 999920077649821850) (lf 1135012667535720512) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 136905775440055) (lf 972874285930905612) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 11208532105) (lf 963869282075697204) (lf 11208532105) (lf 11208532105)) (node (lf 12953575601) (lf 1008900880974020652) (lf 12953575601) (lf 12953575601)) (node (lf 8929278100447367282850) (lf 9298276018015710412876) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1729450434148171840) (lf 972886380693209102) (lf 1729450434148171840) (lf 1729450434148171840)))) (node (node (node (lf 2617319431) (lf 3506497) (lf 6494001601647080685604) (lf 2617319431)) (node (lf 105015105872015) (lf 1080976071694614604) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 8855392014166615818286) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127639725) (lf 114360350629926) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1006739465) (lf 3539313) (lf 1098997068146311216) (lf 1006739465)) (node (lf 9002857884217955877012) (lf 7822194192156302082076) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441748119) (lf 7527136373262611120182) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880243) (lf 8560181037701221892104) (lf 16577880243) (lf 16577880243))) (node (node (lf 1279072875734867980) (lf 1008900880973979692) (lf 1108019663248212084) (lf 1279072875734867980)) (node (lf 1548467) (lf 9298113862040845713436) (lf 1548467) (lf 1548467)) (node (lf 14832804045) (lf 8265105220901695832128) (lf 14832804045) (lf 14832804045)) (node (lf 8121131065) (lf 1044949472155336716) (lf 8121131065) (lf 8121131065))) (node (node (lf 15637815433) (lf 954863182198366262) (lf 15637815433) (lf 15637815433)) (node (lf 55531042054213) (lf 7896161321232462676012) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 8855401042256591503444) (lf 15906676933) (lf 15906676933)) (node (lf 3457297) (lf 6789077440436839301140) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3539273) (lf 8560181053094384680996) (lf 13356032135)) (node (lf 62126769446957) (lf 136347495546947) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8264961099116549947444) (lf 1728595) (lf 1728595)) (node (lf 9298226494919463764140) (lf 1071965573368102982) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 14161436819) (lf 3506557) (lf 9076861034940148318264) (lf 14161436819)) (node (lf 135802102669463) (lf 7084360458003596869660) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 7822338321638029361206) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664576181) (lf 9076861008551869251592) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 15033958556) (lf 878307492130979886) (lf 15033958556) (lf 15033958556)) (node (lf 8389107765) (lf 9150368781461153497132) (lf 8389107765) (lf 8389107765)) (node (lf 1843297) (lf 123151745400904) (lf 1843297) (lf 1843297)) (node (lf 1121531563521802424) (lf 7305586271203111387150) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 8633859947400709554314) (lf 107215269199936) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98531217785703672605851654) (lf 810743595270570030) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6912794663) (lf 85221681618958) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 972878684514353172) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597579) (lf 3457325) (lf 9002749780780306956310) (lf 1597579)) (node (lf 6936768500368374268044) (lf 1135012670153392192) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772262603) (lf 864786791201767470) (lf 15772262603) (lf 15772262603)) (node (lf 16712016103) (lf 828740405016592398) (lf 16712016103) (lf 16712016103))) (node (node (lf 5167620109) (lf 3539287) (lf 936857585284857894) (lf 5167620109)) (node (lf 16308936883) (lf 1135024764781297750) (lf 16308936883) (lf 16308936883)) (node (lf 134704738771155) (lf 918833285265195060) (lf 134704738771155) (lf 134704738771155)) (node (lf 7584210993) (lf 936830095480487944) (lf 7584210993) (lf 7584210993))) (node (node (lf 5838659603) (lf 918820090991370268) (lf 1062963874557165638) (lf 5838659603)) (node (lf 8120639543) (lf 7822284264148849655836) (lf 8120639543) (lf 8120639543)) (node (lf 1007691) (lf 9150593966940080570422) (lf 1007691) (lf 1007691)) (node (lf 65428660084791) (lf 936838891842076684) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10847144907794593103878) (lf 1135002774548742190) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 516151) (lf 9297978762848117375020) (lf 516151) (lf 516151)) (node (lf 1990885) (lf 7896161338824648720460) (lf 1990885) (lf 1990885)) (node (lf 135255903944894) (lf 8781442890692871716878) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 8707754997987748134934) (lf 10000343173)) (node (lf 91277957880799342247591950) (lf 136347495497795) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 130306155323589) (lf 7896125293534955274286) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930605) (lf 114359612391446) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 918828892453707908) (lf 3211625) (lf 972885283463266352) (lf 918828892453707908)) (node (lf 134702591025331) (lf 1135039055815114819) (lf 134702591025331) (lf 134702591025331)) (node (lf 9003002017000365523092) (lf 9298113875234985246772) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1085498367919587536) (lf 972868788104249352) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1261038683465875464) (lf 819749701120606252) (lf 1099005866386817128) (lf 1261038683465875464)) (node (lf 1116998273120780468) (lf 8265060165114212745244) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 8389402717) (lf 9150503900445091135552) (lf 8389402717) (lf 8389402717)) (node (lf 16577781975) (lf 936849886958518284) (lf 16577781975) (lf 16577781975))) (node (node (lf 15637815463) (lf 1080962874132160564) (lf 15637815463) (lf 15637815463)) (node (lf 869299194305118384) (lf 918828887218683948) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7047258181) (lf 1117009263874179150) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 1071971070053826574) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764852231) (lf 3195205) (lf 7305703376888051138596) (lf 4764852231)) (node (lf 8781442908838841073806) (lf 1135019264605519939) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 61028197523471) (lf 8855401021365870575662) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057823917) (lf 114361021718576) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1225005487863463944) (lf 3277175) (lf 936856486981173304) (lf 1225005487863463944)) (node (lf 31339772698647) (lf 9150359765465805717532) (lf 31339772698647) (lf 31339772698647)) (node (lf 135804250415303) (lf 8265006136212335362102) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306159701) (lf 1044949471886901256) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 14832345229) (lf 1080971124496269356) (lf 14832345229) (lf 14832345229)) (node (lf 1564843) (lf 9150666010240467468316) (lf 1564843) (lf 1564843)) (node (lf 14832738461) (lf 8855446067257749012544) (lf 14832738461) (lf 14832738461)) (node (lf 136905775554793) (lf 1062968268711362572) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1044931881714614408) (lf 1008913531129298998) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 97926681115941660810297348) (lf 8265105209906579554348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15369543845) (lf 9150666041026793046100) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 9002686729286012026900) (lf 3277077) (lf 3277077)))) (node (node (node (lf 73733) (lf 3457357) (lf 1062963872275464228) (lf 73733)) (node (lf 11879702701) (lf 138551552344142) (lf 11879702701) (lf 11879702701)) (node (lf 16309199059) (lf 864790089333997620) (lf 16309199059) (lf 16309199059)) (node (lf 13503521126143666995246) (lf 130855843618926) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 5704491029) (lf 3244417) (lf 8707755023276515573828) (lf 5704491029)) (node (lf 105015642742935) (lf 7822230220953321111580) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930391) (lf 9150503894947532996662) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104933028021) (lf 7231763265011608305676) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1368227) (lf 95662746656814) (lf 1368227) (lf 1368227)) (node (lf 12953559221) (lf 7527082324569524437036) (lf 12953559221) (lf 12953559221)) (node (lf 15101321425) (lf 963886874261880904) (lf 15101321425) (lf 15101321425)) (node (lf 1007731) (lf 9002686725987477143566) (lf 1007731) (lf 1007731))) (node (node (lf 26941055082509) (lf 105564055650368) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200121538) (lf 7896017207143898185774) (lf 126458200121538) (lf 126458200121538)) (node (lf 15638257831) (lf 114359612276744) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 9002893894868871446548) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 1106053) (lf 3260709) (lf 1062963871201722388) (lf 1106053)) (node (lf 90671650296583557193433100) (lf 963875884313002048) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729259987013) (lf 7084369475098456277038) (lf 57729259987013) (lf 57729259987013)) (node (lf 16577781927) (lf 882790748511567884) (lf 16577781927) (lf 16577781927))) (node (node (lf 5033271307) (lf 3457359) (lf 1062968270321975332) (lf 5033271307)) (node (lf 132504104607919) (lf 1080980469741125716) (lf 132504104607919) (lf 132504104607919)) (node (lf 1744981) (lf 8855301945472603127860) (lf 1744981) (lf 1744981)) (node (lf 132507192058031) (lf 1108015258960576620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117110136283283) (lf 783712101566103580) (lf 1062963874422947908) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 9297969746852769595420) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221012) (lf 1080963973643878454) (lf 136354006221012) (lf 136354006221012)) (node (lf 139104664461493) (lf 9002650696090946486284) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10773348923200854310916) (lf 963865983540813870) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12685058205) (lf 8855247897879028072492) (lf 12685058205) (lf 12685058205)) (node (lf 1013431976714764496) (lf 1117010363385823304) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 139104597410012) (lf 6789149494732342476814) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 872488965) (lf 3506479) (lf 972874286601994262) (lf 872488965)) (node (lf 8707709976289488437388) (lf 5235081283) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124504285601153092) (lf 9150449847353957941294) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117024664621465828) (lf 1044920335231418382) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 112710479093899) (lf 3539291) (lf 1098992669428711462) (lf 112710479093899)) (node (lf 1482805) (lf 1080987068958376032) (lf 1482805) (lf 1482805)) (node (lf 121510599237781) (lf 9150503893848021368884) (lf 121510599237781) (lf 121510599237781)) (node (lf 13577312605488510992432) (lf 7305586267904576503816) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838921751) (lf 1008892084880957468) (lf 1062968272603676742) (lf 5838921751)) (node (lf 11511308769138242404404) (lf 918820090991411228) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 1810587) (lf 918839882200711232) (lf 1810587) (lf 1810587)) (node (lf 16712130803) (lf 7305658327697637818380) (lf 16712130803) (lf 16712130803))) (node (node (lf 15503581351) (lf 98966985834548) (lf 15503581351) (lf 15503581351)) (node (lf 12819292335) (lf 8265006130714777223212) (lf 12819292335) (lf 12819292335)) (node (lf 1892547) (lf 9150548943038434689100) (lf 1892547) (lf 1892547)) (node (lf 8389533761) (lf 9002839848374808018958) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13221601413) (lf 3473723) (lf 1098992668354969622) (lf 13221601413)) (node (lf 97318524477583) (lf 112155421147203) (lf 97318524477583) (lf 97318524477583)) (node (lf 130305886822541) (lf 954858784151945262) (lf 130305886822541) (lf 130305886822541)) (node (lf 110016382146554406048989228) (lf 792723704772952100) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5301985295) (lf 3195245) (lf 1062963873080770608) (lf 5301985295)) (node (lf 134702591025301) (lf 6420241642551826022428) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996332616565440534) (lf 8855446060660679245876) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1990771) (lf 9002803816279254106120) (lf 1990771) (lf 1990771))) (node (node (lf 1286299) (lf 94562832375852) (lf 1108019662711341172) (lf 1286299)) (node (lf 516147) (lf 963856087936253980) (lf 516147) (lf 516147)) (node (lf 8389369933) (lf 1080969471202017344) (lf 8389369933) (lf 8389369933)) (node (lf 8121147509) (lf 972885281047347212) (lf 8121147509) (lf 8121147509))) (node (node (lf 11879620745) (lf 1135014320561684532) (lf 11879620745) (lf 11879620745)) (node (lf 680003) (lf 9150503889449974857772) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1135024762163740750) (lf 7852564517) (lf 7852564517)) (node (lf 3514795) (lf 1071975468100337678) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 9002803831672416895012) (lf 11208302727)) (node (lf 35737416622125) (lf 123156241842254) (lf 35737416622125) (lf 35737416622125)) (node (lf 100949364644899552838074382) (lf 9298167915131978907694) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 118759605100600) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1543675923) (lf 3187075) (lf 1044949475108126776) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 783712102304301084) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804116164759) (lf 100060793208886) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528305913909) (lf 1044953869933412360) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 157236471513102) (lf 1135014320024813612) (lf 157236471513102) (lf 157236471513102)) (node (lf 1548349) (lf 7084333445201925619756) (lf 1548349) (lf 1548349)) (node (lf 794719) (lf 9298276011418640646208) (lf 794719) (lf 794719)) (node (lf 136905775325369) (lf 5534689832924518449166) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3154485291) (lf 1116992771199623222) (lf 3154485291) (lf 3154485291)) (node (lf 954875284410613892) (lf 9150593961442522431532) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7047274567) (lf 9150666042126304673878) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 972868788909555732) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 1062968269248233492) (lf 1597573)) (node (lf 130303739125925) (lf 1008913531800387648) (lf 130303739125925) (lf 130303739125925)) (node (lf 1477237857281687620) (lf 7822239238048180518958) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 66528037642313) (lf 698139315632504846) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11476787339) (lf 3424597) (lf 972874287675736102) (lf 11476787339)) (node (lf 16174817457) (lf 1135023667417153620) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879364) (lf 98961281581108) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1080995317913796782) (lf 6493893499862860808200) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 810733704834072708) (lf 864780749122306076) (lf 1044953873959944260) (lf 810733704834072708)) (node (lf 9076653868811560468630) (lf 7896026204447548293148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 761939) (lf 9150539923744552026166) (lf 761939) (lf 761939)) (node (lf 9298276040563618513076) (lf 936830095748923404) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 11611185285) (lf 1008913530592428078) (lf 11611185285) (lf 11611185285)) (node (lf 16980091037) (lf 819749695013699628) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 1117024657037197384) (lf 876647) (lf 876647)) (node (lf 1139544861982818492) (lf 6789194530728616263694) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 1409392645) (lf 3375413) (lf 936849887629606934) (lf 1409392645)) (node (lf 26941189316623) (lf 116561319460936) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724082885) (lf 954858784151896110) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 792718756500865044) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 3440993) (lf 1108004266729979942) (lf 112711552835717)) (node (lf 64325255864341) (lf 1135030262339436640) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206597) (lf 1008905279020580916) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507192074449) (lf 6493992579054663139336) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963870385950048390) (lf 1080971123422527516) (lf 9076861042636729712710) (lf 963870385950048390)) (node (lf 12953526455) (lf 1008892084880998428) (lf 12953526455) (lf 12953526455)) (node (lf 1728715) (lf 1008911876090298432) (lf 1728715) (lf 1728715)) (node (lf 16712130775) (lf 7231916387398939181068) (lf 16712130775) (lf 16712130775))) (node (node (lf 8486322024707295297670) (lf 98961281540148) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 94563235069996) (lf 4362543153) (lf 4362543153)) (node (lf 1925283) (lf 9298167931624653324364) (lf 1925283) (lf 1925283)) (node (lf 8120967233) (lf 972885281181564942) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1105927) (lf 3408193) (lf 1098997066401480726) (lf 1105927)) (node (lf 96218744414351) (lf 1008918477656555596) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854109071898132620) (lf 1116988373153202222) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057873101) (lf 114360216150052) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 11678113930) (lf 3342703) (lf 1044953872617766960) (lf 11678113930)) (node (lf 9002857885867424759972) (lf 774704902646890524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 103367511432038389123694614) (lf 9298239976024551850036) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443662547) (lf 972885280778911752) (lf 16443662547) (lf 16443662547))) (node (node (lf 1279055281468375052) (lf 954857689941966892) (lf 1108013066178445416) (lf 1279055281468375052)) (node (lf 1007667) (lf 8265096193911231774748) (lf 1007667) (lf 1007667)) (node (lf 15101305037) (lf 8855392024062220468288) (lf 15101305037) (lf 15101305037)) (node (lf 8121147449) (lf 8560181039900245147660) (lf 8121147449) (lf 8121147449))) (node (node (lf 15637717129) (lf 918834384642531382) (lf 15637717129) (lf 15637717129)) (node (lf 1728707) (lf 1080958476085739564) (lf 1728707) (lf 1728707)) (node (lf 15638241477) (lf 1117024657037197390) (lf 15638241477) (lf 15638241477)) (node (lf 3375377) (lf 8781695092272004923406) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3424585) (lf 972885282657959972) (lf 13355835527)) (node (lf 62126769446959) (lf 131948912164931) (lf 62126769446959) (lf 62126769446959)) (node (lf 131956429430988) (lf 7084369478396991160372) (lf 131956429430988) (lf 131956429430988)) (node (lf 9298240007368016167084) (lf 1071964473856475204) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 14161191059) (lf 3416479) (lf 1107999869891428408) (lf 14161191059)) (node (lf 135802505339063) (lf 9150368772665060474908) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 1116992771199664182) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641320661) (lf 1108004264716713992) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1835164) (lf 878301994572759086) (lf 1835164) (lf 1835164)) (node (lf 8389140541) (lf 7895990184446622285868) (lf 8389140541) (lf 8389140541)) (node (lf 15101321431) (lf 1135019264605519944) (lf 15101321431) (lf 15101321431)) (node (lf 136904835801273) (lf 6124994650483552600078) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 15772000427) (lf 105557948629027) (lf 15772000427) (lf 15772000427)) (node (lf 1630279) (lf 9298276000423524368428) (lf 1630279) (lf 1630279)) (node (lf 7449927719) (lf 9298240000213807661152) (lf 7449927719) (lf 7449927719)) (node (lf 3473693) (lf 972874286467776532) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597575) (lf 3326247) (lf 6493992586751244533782) (lf 1597575)) (node (lf 130304007577741) (lf 1116998271643877440) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663051) (lf 9150404811357684154414) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 747682759824424974) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 1155085) (lf 3408215) (lf 7305793449980110340134) (lf 1155085)) (node (lf 7717969971) (lf 1080981565829988419) (lf 7717969971) (lf 7717969971)) (node (lf 102762974726246480931749908) (lf 1080962874132201524) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 62129856946225) (lf 6051198663690790535176) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 954862087519248516) (lf 85766739353628) (lf 9076861041537218084932) (lf 954862087519248516)) (node (lf 66524279136309) (lf 864776895194464284) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 9150548930943806783542) (lf 778315) (lf 778315)) (node (lf 9298276040562678857908) (lf 6125057699778824273932) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 8412526040113556504708) (lf 1116988376039227438) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4362592303) (lf 8264961094718503436332) (lf 4362592303) (lf 4362592303)) (node (lf 106994141370981130044981282) (lf 1080976068271784012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16510730430) (lf 972874286065123342) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 4630683653) (lf 3522869) (lf 972885281718435862) (lf 4630683653)) (node (lf 61026049810471) (lf 123158389325896) (lf 61026049810471) (lf 61026049810471)) (node (lf 112713566560397) (lf 1135002771931070510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1071986469458493610) (lf 118757658886164) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 918828891447050372) (lf 3195235) (lf 8707691961886615994416) (lf 918828891447050372)) (node (lf 93091568025198314593337364) (lf 1117024657037197379) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8117540287063797563540) (lf 8265096207105371308084) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507057856689) (lf 8781388844198808289288) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 3825393685) (lf 1134992876326379548) (lf 134154915807348) (lf 3825393685)) (node (lf 136902151184565) (lf 918820091125661724) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 918839882334961728) (lf 1810525) (lf 1810525)) (node (lf 136905775308983) (lf 8560081960708442816524) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 15637733541) (lf 1008905279020490804) (lf 15637733541) (lf 15637733541)) (node (lf 12953559225) (lf 1080958476085690412) (lf 12953559225) (lf 12953559225)) (node (lf 1876069) (lf 963886874261880910) (lf 1876069) (lf 1876069)) (node (lf 1729448235124916288) (lf 118761215606798) (lf 1729448235124916288) (lf 1729448235124916288)))) (node (node (node (lf 4764803079) (lf 3522881) (lf 936839992964333604) (lf 4764803079)) (node (lf 131403384938639) (lf 1080976068271767619) (lf 131403384938639) (lf 131403384938639)) (node (lf 43435743043599) (lf 9150539919346505515054) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 828759098861748272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3288457229) (lf 3473779) (lf 1108004267401068592) (lf 3288457229)) (node (lf 9002857885867424645268) (lf 7895981168451274506268) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610110881991) (lf 864791189248278582) (lf 122610110881991) (lf 122610110881991)) (node (lf 16309182643) (lf 8707754990291166740488) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478164998020038557708) (lf 1008913530458210348) (lf 9076861061328427384936) (lf 10478164998020038557708)) (node (lf 1548459) (lf 8855401011470265925660) (lf 1548459) (lf 1548459)) (node (lf 16980353237) (lf 8855401031261475225664) (lf 16980353237) (lf 16980353237)) (node (lf 66528306077753) (lf 1062963870664851468) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15637880969) (lf 963870386754863158) (lf 15637880969) (lf 15637880969)) (node (lf 97926681115943860034904130) (lf 8855392013067104190508) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906676901) (lf 8855446078252865290324) (lf 15906676901) (lf 15906676901)) (node (lf 3490065) (lf 936831195797438484) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3375437) (lf 9002902910864219226148) (lf 7305658333200028598407)) (node (lf 7583703085) (lf 136352529055822) (lf 7583703085) (lf 7583703085)) (node (lf 5839167571) (lf 8855256909476329340980) (lf 5839167571) (lf 5839167571)) (node (lf 9298240007367613317292) (lf 14497218715) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1220629) (lf 3539325) (lf 936857587298123844) (lf 1220629)) (node (lf 100617327796375) (lf 810733699665920028) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 7896125297933001785398) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 134706483601589) (lf 9003083039456151584776) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 303139) (lf 107214061240366) (lf 303139) (lf 303139)) (node (lf 4094009373) (lf 9297942734051098345516) (lf 4094009373) (lf 4094009373)) (node (lf 193520556818524) (lf 131948912164936) (lf 193520556818524) (lf 193520556818524)) (node (lf 1121531562716496056) (lf 936831195394785294) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1417261) (lf 918839888039215168) (lf 1417261) (lf 1417261)) (node (lf 98531217821732469624815622) (lf 7527082325669036064814) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040927463) (lf 96767426125872) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 9002839851673342902292) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3506477) (lf 936839992024809494) (lf 1335443)) (node (lf 8707709976289488486564) (lf 1135012667535679552) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 7822284274044454305838) (lf 13758980235) (lf 13758980235)) (node (lf 136905372803301) (lf 882790748645785614) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5167751181) (lf 3359067) (lf 972886382303821862) (lf 5167751181)) (node (lf 12282388627) (lf 1135024762163740739) (lf 12282388627) (lf 12282388627)) (node (lf 134704470319301) (lf 7822338320538517733428) (lf 134704470319301) (lf 134704470319301)) (node (lf 7584194665) (lf 972858892499451912) (lf 7584194665) (lf 7584194665))) (node (node (lf 450583) (lf 85767142006812) (lf 1071971073811923014) (lf 450583)) (node (lf 4362543157) (lf 7896071240443822080028) (lf 4362543157) (lf 4362543157)) (node (lf 12765696389844770111562) (lf 9298167919530025418806) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 65427854778423) (lf 972867688861040652) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 10847144912192639614982) (lf 1135002771931029550) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 516143) (lf 864785691287486508) (lf 516143) (lf 516143)) (node (lf 1876163) (lf 8265096220299510841420) (lf 1876163) (lf 1876163)) (node (lf 8389599345) (lf 9002803819577788989454) (lf 8389599345) (lf 8389599345)))) (node (node (node (lf 11074084997) (lf 3178809) (lf 9002902903167637831702) (lf 11074084997)) (node (lf 91277957943850287122169870) (lf 136352529055816) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724033677) (lf 8265060175009817395246) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722466349) (lf 118757658902550) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1171471) (lf 3228009) (lf 936857585955946544) (lf 1171471)) (node (lf 99517816152213) (lf 1135039060579942512) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002018649834291348) (lf 8265105214304626065460) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1085498367919587504) (lf 9002758780282980319240) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 153933104447496) (lf 864785697394393132) (lf 1108013065641574504) (lf 153933104447496)) (node (lf 516157) (lf 8855355975473992138780) (lf 516157) (lf 516157)) (node (lf 6510321693) (lf 9298077853035035983936) (lf 6510321693) (lf 6510321693)) (node (lf 16577781943) (lf 972878683977482252) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416508041) (lf 1080971125033140276) (lf 12416508041) (lf 12416508041)) (node (lf 1597507) (lf 7822338316140471222316) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 1135023662652096590) (lf 7047258149) (lf 7047258149)) (node (lf 3293443) (lf 1098992667818098702) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617434119) (lf 3293509) (lf 936845490522554404) (lf 2617434119)) (node (lf 8781505959783715651726) (lf 1135019269370642508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12322920488879339946054) (lf 9150548926545760272430) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 139104396091597) (lf 118759068229680) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 149534520999944) (lf 3309943) (lf 972885284000137272) (lf 149534520999944)) (node (lf 65424767508519) (lf 9297933718055750565916) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441649815) (lf 8855301946572114755638) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306159669) (lf 1062963870396416008) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8117414155484147122316) (lf 1116987276527599660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564827) (lf 9298239962830412316700) (lf 1564827) (lf 1564827)) (node (lf 16980353181) (lf 9150593972437638709312) (lf 16980353181) (lf 16980353181)) (node (lf 136905775554777) (lf 1098997065730392076) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1044936279761125512) (lf 1080963977066709046) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 97926681115943859833552900) (lf 8855401020266358947884) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9003074085041038983332) (lf 9298239993616737894484) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375385) (lf 6493992585651732906004) (lf 3375385) (lf 3375385)))) (node (node (node (lf 598025) (lf 3490125) (lf 1071971071530221604) (lf 598025)) (node (lf 106114751783085) (lf 963886879429279828) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309215443) (lf 864790089736650804) (lf 16309215443) (lf 16309215443)) (node (lf 110620845065368920025317422) (lf 127557845606504) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 5704687637) (lf 3342721) (lf 9002902928456405270596) (lf 5704687637)) (node (lf 135802505322663) (lf 7896017197248293535772) (lf 135802505322663) (lf 135802505322663)) (node (lf 136904298930389) (lf 9298077847537477845046) (lf 136904298930389) (lf 136904298930389)) (node (lf 136905641205973) (lf 7305550241306580729868) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1400995) (lf 107214061289518) (lf 1400995) (lf 1400995)) (node (lf 12953559213) (lf 810742496161595436) (lf 12953559213) (lf 12953559213)) (node (lf 123709890961617) (lf 1080980466318344264) (lf 123709890961617) (lf 123709890961617)) (node (lf 1007723) (lf 9076473702282449567758) (lf 1007723) (lf 1007723))) (node (node (lf 59926672416805) (lf 105558351306816) (lf 59926672416805) (lf 59926672416805)) (node (lf 117661100425350) (lf 8264952088618760306734) (lf 117661100425350) (lf 117661100425350)) (node (lf 16577847527) (lf 118757658787848) (lf 16577847527) (lf 16577847527)) (node (lf 3522847) (lf 936857584076898324) (lf 3522847) (lf 3522847)))))) (node (node (node (node (node (lf 1138821) (lf 3309861) (lf 1098992668220751892) (lf 1138821)) (node (lf 90673421238059478307651620) (lf 963875879145463872) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 40136939708425) (lf 819750794525327406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15503777959) (lf 114359612309516) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 3539279) (lf 1108004266595762212) (lf 9597722763)) (node (lf 12953460909) (lf 1080980466318344259) (lf 12953460909) (lf 12953460909)) (node (lf 46734814781461) (lf 9150449850652492824628) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194287) (lf 936825697433911304) (lf 16175194287) (lf 16175194287))) (node (node (lf 117108525670533) (lf 810737553593761820) (lf 1071971073677705284) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 819740898920677404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007638) (lf 1116992771199713334) (lf 136354476007638) (lf 136354476007638)) (node (lf 139104664330421) (lf 6051198665889813790732) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10773348927598900822020) (lf 1008901980485435427) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 16980091061) (lf 9150395803058917769260) (lf 16980091061) (lf 16980091061)) (node (lf 876645) (lf 1135024762163740744) (lf 876645) (lf 876645)) (node (lf 139104597409980) (lf 936839991487938574) (lf 139104597409980) (lf 139104597409980)))) (node (node (node (lf 1409359877) (lf 3522863) (lf 8707655918795945803798) (lf 1409359877)) (node (lf 1433647) (lf 13086867528) (lf 1433647) (lf 1433647)) (node (lf 12249052438445024641036) (lf 9298023799943902789678) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925227) (lf 1071941932995690510) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 3318163) (lf 1107999868683468838) (lf 112711552835723)) (node (lf 64324987412517) (lf 1117015863829921888) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771141) (lf 9298077846437966217268) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507192107241) (lf 936831194992132104) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 100065692762246) (lf 1008913529384468508) (lf 1098997069622706246) (lf 100065692762246)) (node (lf 106115288719541) (lf 85767142047772) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827027) (lf 105558351347776) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 972868788372684812) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 12282290311) (lf 107214463893556) (lf 12282290311) (lf 12282290311)) (node (lf 1564855) (lf 8855301941074556616748) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 9298122895628379537484) (lf 1892515) (lf 1892515)) (node (lf 8389402689) (lf 9076626824669780443150) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 11074183301) (lf 3506491) (lf 1107999867609726998) (lf 11074183301)) (node (lf 131403519221927) (lf 954875282128011340) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898132676) (lf 963865983540903982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016824881924623630434348) (lf 882795697320525860) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 95667109314694) (lf 3244397) (lf 1071971072335527984) (lf 95667109314694)) (node (lf 103915996881045) (lf 6641602571436743295004) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104422856248672278) (lf 9150593965840568942644) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986913395) (lf 936849886690082824) (lf 7986913395) (lf 7986913395))) (node (node (lf 1269907) (lf 107213927022636) (lf 1062977069904658536) (lf 1269907)) (node (lf 516139) (lf 1080949679992717340) (lf 516139) (lf 516139)) (node (lf 6241755165) (lf 1116998268757852224) (lf 6241755165) (lf 6241755165)) (node (lf 66528440393833) (lf 8707745985290935238668) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 15637815461) (lf 864791194952532022) (lf 15637815461) (lf 15637815461)) (node (lf 1614019) (lf 9298077842039919706156) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 1080987063388209230) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 1098997065864609806) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 9076590807967389319204) (lf 13355786375)) (node (lf 3288719405) (lf 123151745400899) (lf 3288719405) (lf 3288719405)) (node (lf 132506252353741) (lf 9150666020136072118318) (lf 132506252353741) (lf 132506252353741)) (node (lf 130307497500845) (lf 891820488761327684) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10109185075051545919507) (lf 3219847) (lf 1062963873617641528) (lf 10109185075051545919507)) (node (lf 93696104730988573316399126) (lf 7895990175650529263644) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804653068487) (lf 963870381587365942) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727329169461) (lf 1062968268442927112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1288081174635397134) (lf 810743601377476654) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 4362575925) (lf 783720897994670124) (lf 4362575925) (lf 4362575925)) (node (lf 6376054863) (lf 112155421147208) (lf 6376054863) (lf 6376054863)) (node (lf 136905641238745) (lf 936830095883141134) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 3020251147) (lf 1116999922186387510) (lf 3020251147) (lf 3020251147)) (node (lf 1026932878448541828) (lf 9298167914032467279916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 9298239994716249522262) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 9002758786880050085908) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138823) (lf 3227943) (lf 1098997066267262996) (lf 1138823)) (node (lf 130303739125901) (lf 1080969474624847936) (lf 130303739125901) (lf 130303739125901)) (node (lf 1477220814650114056) (lf 7896026214343152943150) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 13282196226605860044900) (lf 698140415144149006) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 13624270987) (lf 3473749) (lf 8707655927592038826022) (lf 13624270987)) (node (lf 1080969475564880044) (lf 1008923970718318659) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 12544200348022960848916) (lf 954862082686779444) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1974385) (lf 936826796945555464) (lf 1974385) (lf 1974385))) (node (node (lf 954848892909928580) (lf 864776894858919964) (lf 1062968272469459012) (lf 954848892909928580)) (node (lf 1515577) (lf 8855256896282189807644) (lf 1515577) (lf 1515577)) (node (lf 761931) (lf 9298113876334496874550) (lf 761931) (lf 761931)) (node (lf 9298276040563618382004) (lf 972858892767887372) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 15369347237) (lf 1080959579020197934) (lf 15369347237) (lf 15369347237)) (node (lf 9298023808193998979228) (lf 7527091331768779194412) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 843843) (lf 1135039055815114824) (lf 843843) (lf 843843)) (node (lf 16577847519) (lf 7231916388498450808846) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 2483134469) (lf 3391797) (lf 972878684648570902) (lf 2483134469)) (node (lf 61026184060967) (lf 117658683621448) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323595) (lf 1008901980485648430) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 792714906532446228) (lf 15906726059) (lf 15906726059))) (node (node (lf 112711552966797) (lf 3473761) (lf 9076861025044543668262) (lf 112711552966797)) (node (lf 64324987297813) (lf 1135030259721961539) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510330671253) (lf 1080962874132250676) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192074417) (lf 7305649318299359805448) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117659959222406) (lf 1116982328255512604) (lf 127557846040680) (lf 117659959222406)) (node (lf 136902151184567) (lf 1080949679992668188) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 1080969471201968192) (lf 1728667) (lf 1728667)) (node (lf 16712130743) (lf 7305703363693911605260) (lf 16712130743) (lf 16712130743))) (node (node (lf 11879637157) (lf 954862087988478004) (lf 11879637157) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 954857684640268332) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990851) (lf 9150666036628746534988) (lf 1990851) (lf 1990851)) (node (lf 7584096321) (lf 9002893891570336563214) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1006706695) (lf 3440961) (lf 1108004265656238102) (lf 1006706695)) (node (lf 131403384971431) (lf 1008918473160097859) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854107422429315212) (lf 1135002771931119662) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507057873069) (lf 792724804284579878) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 11678113926) (lf 3457393) (lf 1062968271127281712) (lf 11678113926)) (node (lf 9002857885867424759956) (lf 7527046286976412385308) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748167) (lf 9298276004821570879540) (lf 119311441748167) (lf 119311441748167)) (node (lf 16443662515) (lf 936857583271591944) (lf 16443662515) (lf 16443662515))) (node (node (lf 1279072873654419468) (lf 963864884029186092) (lf 1071986468182671468) (lf 1279072873654419468)) (node (lf 11585104751533025017898) (lf 8855392004271011168284) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16980386013) (lf 9150539929242110165056) (lf 16980386013) (lf 16980386013)) (node (lf 66528440295481) (lf 8707754992490189996044) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12416589961) (lf 100066497511478) (lf 12416589961) (lf 12416589961)) (node (lf 1613893) (lf 1116987273641574444) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1135039055815114830) (lf 15638241445) (lf 15638241445)) (node (lf 3408145) (lf 8781713106670514438158) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3457353) (lf 936857585150640164) (lf 11208417415)) (node (lf 7583703087) (lf 131954482479182) (lf 7583703087) (lf 7583703087)) (node (lf 16107962577) (lf 819754093060210740) (lf 16107962577) (lf 16107962577)) (node (lf 8855504637150434525356) (lf 114362498113606) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12013723795) (lf 3441021) (lf 1044953873154637880) (lf 12013723795)) (node (lf 101717107859607) (lf 9297942725255005323292) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1135007169977581622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641320629) (lf 8781713103371979554824) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 15033958556) (lf 864786796906020910) (lf 15033958556) (lf 15033958556)) (node (lf 4094074925) (lf 8264925065921484406828) (lf 4094074925) (lf 4094074925)) (node (lf 1843423) (lf 116553870327880) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933528) (lf 6493929531958414721038) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 11745452171) (lf 105564055601216) (lf 11745452171) (lf 11745452171)) (node (lf 47834058006599) (lf 6715425586424339398702) (lf 47834058006599) (lf 47834058006599)) (node (lf 7986798663) (lf 9298276029010826690656) (lf 7986798663) (lf 7986798663)) (node (lf 3490077) (lf 9002803822876323872788) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3375405) (lf 936838892513165334) (lf 1204363)) (node (lf 130304812884133) (lf 1116998268757762112) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 9297978763947629002798) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803303) (lf 792718756098211854) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3020005387) (lf 3424599) (lf 936856485773213734) (lf 3020005387)) (node (lf 12282405043) (lf 1080981571400237142) (lf 12282405043) (lf 12282405043)) (node (lf 12544308438262509764628) (lf 1116991671688036404) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7584211049) (lf 6124985639985762959368) (lf 7584211049) (lf 7584211049))) (node (node (lf 1237015) (lf 107212853280796) (lf 118761216065606) (lf 1237015)) (node (lf 4362543159) (lf 7527136358968959959068) (lf 4362543159) (lf 4362543159)) (node (lf 1007711) (lf 9298122883533751631926) (lf 1007711) (lf 1007711)) (node (lf 2023543) (lf 6493992581253686394892) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 1116988373153112110) (lf 1368103) (lf 1368103)) (node (lf 532543) (lf 8855256905078282829868) (lf 532543) (lf 532543)) (node (lf 1892581) (lf 1117004865827618892) (lf 1892581) (lf 1892581)) (node (lf 16510599358) (lf 8560081961807954444302) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 936857584211116054) (lf 4630814725)) (node (lf 61026049777679) (lf 131948912115779) (lf 61026049777679) (lf 61026049777679)) (node (lf 130305886871693) (lf 918829986730311726) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 792716006044074006) (lf 1941613) (lf 1941613))) (node (node (lf 918828892453707914) (lf 3342691) (lf 9002839867066505691184) (lf 918828892453707914)) (node (lf 93091568025198314593222676) (lf 1117024662070427760) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9003002018649834406036) (lf 8855392017465150701620) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507057660081) (lf 9002749773083725561864) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3825393673) (lf 783720904101576748) (lf 135254427435126) (lf 3825393673)) (node (lf 16711622837) (lf 7822338307344378200092) (lf 16711622837) (lf 16711622837)) (node (lf 6510321749) (lf 7896125303430559924288) (lf 6510321749) (lf 6510321749)) (node (lf 16577880279) (lf 8707655913298387664908) (lf 16577880279) (lf 16577880279))) (node (node (lf 12416589991) (lf 1008913530995081268) (lf 12416589991) (lf 12416589991)) (node (lf 12953559217) (lf 1116987273641525292) (lf 12953559217) (lf 12953559217)) (node (lf 7315726437) (lf 1008922871206674510) (lf 7315726437) (lf 7315726437)) (node (lf 3187075) (lf 1044949472289554446) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1543626759) (lf 3547567) (lf 6789194542823244169252) (lf 1543626759)) (node (lf 7010555477762724118670) (lf 1080976073842098252) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 61029271330887) (lf 9298113871936450363438) (lf 61029271330887) (lf 61029271330887)) (node (lf 139104396091621) (lf 882802294390292528) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3288457225) (lf 3277173) (lf 9076861030542101807152) (lf 3288457225)) (node (lf 1499191) (lf 8264916049926136627228) (lf 1499191) (lf 1499191)) (node (lf 135804653084887) (lf 7822284278442500816950) (lf 135804653084887) (lf 135804653084887)) (node (lf 1108019665060905138) (lf 9002902895471056437256) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 10537312397) (lf 1080958479508570156) (lf 9076870070726705397868) (lf 10537312397)) (node (lf 1548443) (lf 9150548916650155622428) (lf 1548443) (lf 1548443)) (node (lf 14832803997) (lf 9150548936441364922432) (lf 14832803997) (lf 14832803997)) (node (lf 8121032761) (lf 1098992667683880972) (lf 8121032761) (lf 8121032761))) (node (node (lf 828759099600830600) (lf 963870381587324982) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 97926090784102505085681668) (lf 9150539918246993887276) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16443547845) (lf 9150593983432754987092) (lf 16443547845) (lf 16443547845)) (node (lf 3522833) (lf 972859992816402452) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3391821) (lf 118761215787044) (lf 1122313)) (node (lf 7583834161) (lf 138549404860494) (lf 7583834161) (lf 7583834161)) (node (lf 5839151123) (lf 9150404814656219037748) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 127557308735592) (lf 1957999) (lf 1957999))) (node (node (lf 46731190509587) (lf 3383707) (lf 972886384317087812) (lf 46731190509587)) (node (lf 135801968418983) (lf 7527082315773431414812) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709622509781) (lf 8265060179407863906358) (lf 123709622509781) (lf 123709622509781)) (node (lf 139104933028069) (lf 5534662810227242549260) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 319523) (lf 918829986596020270) (lf 319523) (lf 319523)) (node (lf 8389107757) (lf 6715425585324827770924) (lf 8389107757) (lf 8389107757)) (node (lf 123710025179345) (lf 136347495546952) (lf 123710025179345) (lf 123710025179345)) (node (lf 1121530463204868280) (lf 972859992413749262) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 26941055131685) (lf 918839882200670272) (lf 26941055131685) (lf 26941055131685)) (node (lf 98531217821735768159698950) (lf 810743595673223214) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577798375) (lf 698134917183275016) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 936856484565254164) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597587) (lf 3359023) (lf 972868789043773462) (lf 1597587)) (node (lf 8707655931444491223180) (lf 1135014321366990912) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1053954476615417994) (lf 7896071250339426730030) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16175145189) (lf 891797947900542990) (lf 16175145189) (lf 16175145189))) (node (node (lf 42334217805837) (lf 3391835) (lf 118761215803430) (lf 42334217805837)) (node (lf 16308953267) (lf 1135024766928781398) (lf 16308953267) (lf 16308953267)) (node (lf 117112149942421) (lf 7896125296833490157620) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129722695729) (lf 8707529810309797806088) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 712727) (lf 954852741669879836) (lf 1098992671576195142) (lf 712727)) (node (lf 66524816023605) (lf 8855301932278463594524) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 9150666024534118629430) (lf 1827037) (lf 1827037)) (node (lf 13798705064518622167126) (lf 8707601870102859120652) (lf 13798705064518622167126) (lf 13798705064518622167126))) (node (node (lf 88859811120685952352403462) (lf 819754099167117364) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12953575607) (lf 7527136367765052981292) (lf 12953575607) (lf 12953575607)) (node (lf 1876131) (lf 8855392030659290234956) (lf 1876131) (lf 1876131)) (node (lf 8389599329) (lf 7305739393590442262542) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13221568645) (lf 3277113) (lf 118761215672342) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 138546787188803) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323533) (lf 8855355985369596788782) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792233005) (lf 118757323137046) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 385039) (lf 3309929) (lf 972886382974910512) (lf 385039)) (node (lf 134702322573461) (lf 1135043456478969976) (lf 134702322573461) (lf 134702322573461)) (node (lf 1761367) (lf 8855401024664405458996) (lf 1761367) (lf 1761367)) (node (lf 1085498367919390896) (lf 936845488643506184) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 153935386165268) (lf 878307491996762156) (lf 1071986467645800556) (lf 153935386165268)) (node (lf 499763) (lf 9150503880653881835548) (lf 499763) (lf 499763)) (node (lf 6241820749) (lf 954868679756595264) (lf 6241820749) (lf 6241820749)) (node (lf 16577650871) (lf 9002839847275296391180) (lf 16577650871) (lf 16577650871))) (node (node (lf 15637880999) (lf 1116991671687995444) (lf 15637880999) (lf 15637880999)) (node (lf 565315) (lf 7896125292435443646508) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 1008923970718318670) (lf 7315693637) (lf 7315693637)) (node (lf 3350935) (lf 1107999867072856078) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4765048839) (lf 3342661) (lf 972874287541518372) (lf 4765048839)) (node (lf 8781505959783715618958) (lf 116559171977294) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12322848423038629232654) (lf 9298122879135705120814) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104396091565) (lf 1044931880975925296) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 149536802717708) (lf 3342711) (lf 936857586492817464) (lf 149536802717708)) (node (lf 30239992635415) (lf 6715398554930970476572) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 9150449851752004452406) (lf 135804250415255) (lf 135804250415255)) (node (lf 68727597867093) (lf 1071971069651173384) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 157234323701774) (lf 1116987273641484332) (lf 157234323701774) (lf 157234323701774)) (node (lf 1466539) (lf 9298275991627431346204) (lf 1466539) (lf 1466539)) (node (lf 1826911) (lf 9298167925027583557696) (lf 1826911) (lf 1826911)) (node (lf 136905775554745) (lf 1108004264985149452) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1044936280432230536) (lf 1080963973643788342) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 125908377247941) (lf 9150548925446248644652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892455) (lf 8855446079352376918102) (lf 1892455) (lf 1892455)) (node (lf 3408153) (lf 936838892378947604) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9195012228) (lf 3539277) (lf 1098992669294493732) (lf 9195012228)) (node (lf 132503030849709) (lf 963886874261880899) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430134419) (lf 7822284277342989189172) (lf 14430134419) (lf 14430134419)) (node (lf 16175194347) (lf 129756868862060) (lf 16175194347) (lf 16175194347))) (node (node (lf 46732801187861) (lf 138551552344099) (lf 9076689904751377694788) (lf 46732801187861)) (node (lf 135802505322647) (lf 8264952078723155656732) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454570708) (lf 954863182198456374) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 136905641205941) (lf 936826797213990924) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1466531) (lf 954858789453594670) (lf 1466531) (lf 1466531)) (node (lf 12953559197) (lf 7822230229749414133804) (lf 12953559197) (lf 12953559197)) (node (lf 15101305049) (lf 1135023662652096584) (lf 15101305049) (lf 15101305049)) (node (lf 2072701) (lf 6493992582353198022670) (lf 2072701) (lf 2072701))) (node (node (lf 59926672416781) (lf 107215269249088) (lf 59926672416781) (lf 59926672416781)) (node (lf 126457193447558) (lf 8855247898978539700270) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040911047) (lf 698136016963354636) (lf 16040911047) (lf 16040911047)) (node (lf 3178789) (lf 972886381095862292) (lf 3178789) (lf 3178789)))))))
set_option maxRecDepth 524288 in
private def p38959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfd297fd07f09163f7a97ec137202d4bee4248866a5f3001400892f789560b1408952f58e8217f492652f3914e204a978c529088d4bbe3a5908089b316dc30944d389b2134c29952ed8c264a0493588b8a5d708bc0cd52e98b521c2a279c6890b6513c6278852709e54b9e03991e2a5cb11e427752e38d96175c2d952e18bae129c8db5175878e45d296fc02b07b2108409980d701b23f7c7c08f1b25bb055c94752db85c24b3296cc8491182183a96bc029004a3c6a96ac5ef09820fd2185c60300ce1002184c30906b20c2a949c0392525015e02b8083000549860ba9260a5a71c2c14d8674a59b05dc96652d18012001409352cf800a04a2966c5e700ba0672965c6cb0ebe1d02964c3c907f54b1e03683fe85ab1cb4397812a85a30b541a982d0a58b136c1fd52c38b9a1892960c36d06ce0da45c452bf8a3e04be1d38796825704bc008812aa57b1cbc917471581d20432387c6e70dc22d4233ac7150b361c3a338c6750b3219c295dc3510f314ae6478881b91a2206a95bc6e10dca354295ac5e50c254ace40588610336030c94152b183ca08f2957c5db0329127e24f8532a55b1b2c38652ab8d96175c38642ed85da0ba41b152a9813a3d52953c3a506054a960748128a5471d5c7e052a190ee23b4441529f818619e47dd529d8ba646b294dc5e50bce426a0c2c175005e080c0c2529981d2044a94bc6c30c5619ca94ac087018d4a4e04380b4a52305ec0d6c6050359492e1d0924a9077238c41d528f810e02ca946c149028a02ca23dc47b0dad4a2e04380c8a51305f40f58020a50f0b740ce5285802616ca941c5f325030f041f9527f8782017c1fa527d80a6017c76b48d7900a232c46b527b852e0d8a93cc049021d49de0bd86010b6549d607884d3090520ae46c882aa4e718440cd9271819e22e2414c8e5105149be0f48256911b238c44651b7878e00fc1f448e186360c8c668418982ea46dc0c447c18f822382936c3bf07b149ae4728860a4d305d40c2526780c601fa932c2570d19498e34681e906c51b363668532a4c30aa42de8033030d497e3838788817703a408740b7816e001c05d525d8ae21cfc3cb525b8f2a0bc412f5259873604740b15257873a03140b252558746494e3928796a4a31c0c37885b2a49f0e8c2b787970bfa0e042a7878b0c5648fa926c56f2491492e0f4827d04b949261d18798a48f15a408f8161248b131c921d1bb0fed49062ac878aa47f1e243c586cb0ba216ca08ac2850d7904460888009022948f602483e4a477005c00880c88f77000c3dd87b8a47318c420f440380e2100a3f0c7250f2e149c36b44e991c61f82201c3c909d2180c201523787521e6a91ac5cd07c548ce2de8184a4630f248fc522f874e1e52916c4ab0a0548ae26d8400895b12742568532a453023412680c6a44f0dfc0b652258e46162430952238252005c064522182e215440b5521f853e0d8a90ec5530899486e1e485f90801486614b8304a42f01240895215870e0e2c0ca521391ca22e2908c1450a65457e8af8b3f013a2b6a41fc8cb107d47f61e491fca41f0edc1b1520d878e05e40258020a41711e429952098b0210e423452078ba611041f148c991ca2322713ce270a65481640088baa407176c02583e690bb229c42e5201824e005c063480191ce20028ffc6cb0e8147f626e83fca3f717e48f951f989ba1002404c0eb06c51efe3df88088127052404951f7883e14ca8dec08f01911fce8de87f2a3eb0f241fe51f387920ffa8f8c5ff0c0e09628f1c3c923c547be3ce8be4a3db15942b58bcaa3d70e841dd51d9a3b21fca8f4c45f23cf1f0c3fc51e58192005c09351e38c0e0ffa8f0c17b0359477e370870d216d47760778126a3b703a409351d991ee22a28ebc107020600828eac14b02d9474e2d4870ca3a3154c25a51cf8792100a8e6c3c90c0e100a8e5c17b0c0e06b28e4c7570d49220647b88808fb7232c3ed48c791b2231a8e3c6cb0e1520d62a684488f8f1f1c41a51c591b223ea8e1c8e710b54706454889391ee224a8dfc7d51155221623187c38f86221240cc8ed103146f647b88e8a3771f0444b51b985020eea8dbc85d114e201a8dac37d233d46ce41888e30fd546c642d88e7117546be0a480c8a2cf16548b388c2a35b18ac33651ab83d209628d4c5f70c49469e0f48667031e08728d2c5cb0e1a168c31248f38fde23ca467c7c3119d468e0be817f06c5468628787d708c21f1c443519f83d208828cec80b11ca21628cdc27704e22ed28ccc35504b11fa642687d591da1fa23e2c7c50fa9465e1c181e904f6062c8ca843f043946560c583830435464e1b68369177120be476882ea3230f2c1e68532a31f0ddc2a49164a31b11d4263518b857246028c4c3c90bfe461e03883fea30b18ec104518386da0dac599518183d20e0c1b1517f8a9205423e4c7c91126131a8bec18b044545ee1ca8393180d45e611e834b05c945de14982e4a2eb175c1f448b38ffe033e472880a819b033400780ce90ab1f1c42a48278f8e209a3dbc7b711661652411c8d11045207e47b881ea2e711e425b48eb91da23aa8b8c061019145be425916d91ee1fca3fdc8b10ff545ae1a98304a2d30e0c10e516791ca22ca3f7c7c50fdd459604c815322c7037c8b0c7e911da1f3a8afc09901362f128aec565072e058a8adc41b088d) (ReplayFast.packedGroup 6 0x1d4c1d686a10f021ec2221d32d033e3ac4026906f00c6405c03290550bde202c472883d102a212446680611f0208b416d85f300260014008801520f2189431386cb20fe1d4c1d68325026a0a9406a8fdf08860432313c68f0b66189c33e867f20f9067e996906f033e41e4203907720d64c847ef813920d24e5482e813325fe405a462c8e711894cb6996935f272b074483c535fa0f207549af537783fe16fc2119376a6bf4d7c7585349a6923f7a996d32d20ed4e4e2b99391875605c2996d06f20f24cb49c881d31d614e468379069033e41e4203906b26424d629b3c4a70a094c862e69320a65b4cb49b38eb120ba4e4c9c88f80a5e7017c9795393a65a4d9c758807f000e03229c8c0d526e23c6a9c7d06b271b00fc03f536780ee075a9acc1391fbd4cb683b819f20f24cb42e6906b080e0704758532da0f241a40cf81c11d62101c83581391fbe4c86254932c908323dc420834ea63b405c2e1d06907ab04dc758419fa0f2067c1ea85c300da3e040338eb101ae4c7298dc59b0c49170e0338eb100e24d621eac19f20f20f540ea85c2a61b4d4c8db906a8b8741e40cf83d526ce41e40cf8eb107aa170c98e92ff80d2035c7c052b382ee4c6a2e1ceb1202e41dc99081331fbe4acc83790550be605dc1ea804d000a00440e8936b20ba42042fb80d91e36170c0ab930d021a043c835832906664bfc0b9932b033613dc090826b1a554e2e057810ea56706fc1ea444382ae3c6a1ead06f009a4e2c031806507aa41dc82a90170ec24dac84043d5a0ee019482a85f300c23e04031901720d20f0402680050022003c72581351fbe074c9b592b320ba420447280d510b23c6c221815720d6043c059848526a610841ea538ba0de3ac483b9069009a4d64037806920aa3e042f99321078204e47ef80d325663c6c472931510b24e1a9c4c2d702554e1e9a99326a70b17ac22d9280a70716a434645ef85b64caa0cfd07923f617bc758907903aa41bc8349381202e07040e9905520ba067c03f536d85ae476a0cfc5f300be05dc003800900723c6c06a8f81018e049c9b6822705ae067c432538180fe00ec09a8fdea6971c8c9a58814a6ff1cd418444bd8956142225cc4b90a4212f29bec03b00fd4d861e383e8a5e74cac94382d726c242020cfd2f3033d4dee2cc868c905320a4405537986aa095a9b8c03900fd17be83c91fb0bdd4cd616d819ca5bf11141f5522b878e4b7a2f7d06f20ee17bc8349335263919f622d867c8bdf48ac09b8139202e3f7c0749353262a3c6c06993711f0241542f7812909be42029a9c4a909564d4c83545c38b6a392c221906b0b8641fc365935d1fbe04cc9839016a6bb0b1425587108487090c1b1522ba4564d7483493678eda41da9aed35d26f54a1e0bb9286a6bb48ac1e0805526f242049b3905505ba4cac83b93210bde4d747c092fb81a63c6a2f7c05305ba4dac9959017102a4bec2f7537ba3f641ba9bcc76120ed4dde3148644a69f055c059522ba45641bc9bb8f1b01b24d3a9b7c5f102ee066c9b7819ca6ef48ac837928b1f02035c9a7d05d269e4dcc83b534fa02e04dc9a7537582ae05aa9b9c5f9246112962bf84a50a114dc606c81bb20b94d6e2d285a7004117be2f7805526d948ae03d922b210201549b3905526d6405c0bb85ef26b63c6c0698f8126da219445388132656066c9b7c2d7044e48029b6c3c107ea12fc911536b87820b8496a932b26d34bcc432535ba456420499a905d0bde01549458f812566239442c907707824d6c9a7536783764d7e82e933581ae03647c0928b1e3548ae91581d120d204dc09c935f20ed48ae915905ca5bf011422283e6a45748ac96f933520ee04dc80b936586024c129b1c4e10a6548ae837922b20ed4d8626f812ca6bf405c7ef84df25494d7640688e710b64d6e09b8139202e3f7c074804102ae4c9c08752dfa0aa01dc13181d720ee036478d80d71f02021c2f9805302ee17dc7259321088641ac96f92ff2632066a97fc0d91e360f04406881511ce212442d886707b20f6c1fa8421097e4b7496592fea5bf0f0402982d705e64cac80b880d11ce216c96f813300823f7a221c3c70b9a01141f383e9088610d424c853309ae15e4283522b879217dc9155359a5fa41a296ec04101ae4b747c0535782ae0104059535587021e1a9a9c5c320fd4d4639285b285fb1b3c1b142f785ee0bf41b1534f83a241a29a6c6a7267d4d2e42488de916b239c45a8594a69304cc80b534780924a629a2c4b1058a1c42105c04102ae022410580b0a687055c08752878be24a1a9a0c62b0cdd4cfe315868ca67b1a9c2fa868ca67712fc99cc2d702594cde1d48798a65b0f1c9965335837e41a2999c7d50fe94cc60f88362a65f05dc2f882e103394cb602483e8a65705dc2f9819ca65304e49528fdea64f121425483db20d54c9628e889f264723b44558574a643008c01580271fbe41ac254931f878e17341f4531d83a2417298dc22d03354c6611380d0a62f2194979819aa62b055c02080baa53741540bb929b261e073c82e822d0d3e4b640cd530fa536415480b906905b64c3c96653138d3a183a988c4c10d8e1c8a959c17725654c3e34e92d9a5b22052986c157000a0044254810ea6174be4984c75120fd084e109820b06c54c1e179930589be04aa981c5fd0ea24b2c83f53018242)) (q (ReplayFast.packedGroup 6 0x67c040840b081241ac8379077078e0564026805300a2415480b860723f10566758819f0102102c83583c720ee1024837815920ba170c20084a900920fa42cb85d720fe0fec25f84db09ba420480b85e323ba1d1c363872311b6232c40892cd25f910062e18eb1033e0204205906b078e41dc204906f02b2417491284dd00e206dc20090550bbe180c2ff908120fa48a440a88491182392c83f85b90e8e4b1634b860ea4530f1c038840102ee177c9a25225a6923ac28fbc6032589222e96f907c8b873ac40cf8081081641ac1e39077081241bc44584a900920fa42cb85c3202e137496a488ba0d24d64758483d91da222a3f4c7e9075d12be30282f1259502060409076893f03b429943d5895e127a040c15920ba3ac40cf83d5010212fc26d84dd2102405c028813720d220f48ee922525f9477617092fc907b067c04083d509b64bba040c15920ba3ac441e808100a64bf2040c83d07aa067c040901700e247dc8ee90810bc6488c7c092290ed641fc2dc86131172239440592db0c0e17fc82a907d25f705dc11b819aa5b701c48e7522980e20f2420085070bfe15e43c951f7833e4bbc8eec081202e4c1c41e4119877e0f6a040c83d033e4bec82a85e70102420496d88151092230408c86130b7216ec83f906b1c971dac9b34119a3ba020697d90551d6220f41ea876502663f7c97f8081245241aa040c1331fbe180c0cf85e702ee0f2472583bf0b7600ac30988bb1172239c472885b0f72202c1ec9327259a108428182d7023215fc2bc8741000616a4368808123ed4bfe30183c9033e4c2c20052fba62e20f246ec6970c2120f6834931d07aa01c49948eb08c4f05dc0ce44d982ee179c99a43d582b24174758819f20de0f042f2805507aa189c25f83f510ca229c40988bf11ba4bfc95a85890b7216ec83f906b0ed6129c26c92fb1f020ee441e8fdf0266405c26f8069036e42049b79054907b0b1441e833b21020b5c39152ff833e189c97f84df25dd4bfe80b87431d6241bc02a83d5033e17941e08627097e0fd443288a71026056482e931720aa05dc0ce82d702663f7c1dc833b058a4c22313d06f1d620154313908125fe405c981932d20aa4d7c09544d9808a13629afc19f0bca0b5c99588151092230446f92b50b121c829a9c38706c54d169c4819ca65b41bc1ea931782b206dc82e53038c4e47768ee9080a5ff189c840906f07aa3ac402a815920ba4dac97ec1b720a9189e8378627260e0f52975c177270a08dc98b4627a0de0f5480b87651d6204cc3138fdea5bf4c0c0cf43d5a0d23ac402a819f0bca0f0430581dd25be12fc1fa8865114e22fc46e83d5202e137c03790810e9e04e495a8fdf0b124db439152df833e182c0ee90691d624c740379328835b01bc0bd8301035913661e3819f0bca4ad426c85b525be41ea912c5e702ee067440a88491182237c91252dd82ae04320acc15920ed4b5e0bb92eaa5ab01c4200522989521412900c51d112f225c47188a0a3bb1d2c0cf51878bce4aca83cc757033d23f62dd85e10d321842466d323111520f636585d726890ffe351819e82b33ac40cf82630c16076c0f083ff0e861d943b5908120fe1a8c2f185b90c1e22e4472886102b24b9c8374159833e0f04204805525aa056480b43ff84c6067c30581e107fe405c0ed81591d61094e107836282b30bbc0378e4b01ae03647c08f1b24024774914825306c605641da816a8d8b4c1c84043ff84c6067c30581db25ce3ac40998fdf00a2045c131819f0c160ffc0ed44438f0237c21ffc19f20de10242f283c1094a189c25f83f510ca229c45f84430d8a008c01592d720d60f1c254923d07d211142da83ff20f51b160cf906f0bca0f0420484bf07ea218c473885b02f6392c9c3850901ae03642b68f811e36464427a806b010e010423f80208887189c2528e4b09ae1344299819f0bca0f042048627097e0fd443288a7117e036478d92dd086e110a313c19f08120f04282848509524d4c255906b20fe1d4401583db23624ad2221d07b0b6e0ffe34f8610833f41e40cf85f90792110c1ff8eb0888741e40cf85f907921b14313844305c220f484044e789ce4d8a433c07126e5189e31390768d8b461c80b4627888605dc029883d210217c40ce88151092237c83c819f0bf21b141e4862700e2405c0998fdf25f241fc363874510ce1c8a41ec83d20ed219e25f83fa907b41e40cf85f907924b12221d079033e17e41e4844320a91b160cf90790bf20f2436283ff80ce0ffa362d0691d62067c313807125f9189e0cf91fb20f1110e03983fe833f41e40cf8eb1088607548344443a0ee4cb40cf8eb100ca4154031901705b641bc2f984430e86013483c87610ece420483f84c10d8e1c8c46d88cb102217ba221d079033e3ac40ea906f265a067c758806520aa17cc0308f8100c6405c02683c120f241a42f788151092219c22185f50bee41f4840845b09820fda221c6270886417233ec3ab02d5189e0cf8eb103a641e2221d32d033e3ac4032905500c6405c83482db20de17cc0308f81009a0f0483c822d0bde2054424886711be110c840830909820fdc22d907d0c4e172c83f86c70e921c82313c013002a41e4312874d0e46305436286810b65110e996804d20de067c7588063202e019482a85ef102a212447e90790886172c2e4907f20f6) (q (ReplayFast.packedGroup 6 0x6728c2c11f023a339a8b5c62726d20fd28b2c03f0b9a0f9a839c5e70be641ca840c5270b0900b6072802d01061eea83fc4b122e941f603391f4a0f7019c90d50798ade1612049c41d012541de0319267001204a2837d0550b7600d445d91c3023141ae2f29280a0d301648c3505d8bce066a82ac5bb0c21405e2ff91ce91ef45ac1dd48ed8ba60f9a279c5fd09e5181e2fe860691cf0e9c92d48e386ea45922efc0410bbd236e2f391f891ab17ac97548d180d24792465c3772309067e1e3819e916f1a549bb48b1878e4b8a453c76b26b9229602f936a8bdf017c2f748a382ea48ca450d24f24991e0e3bc8782830705d40c1418782ea061a1ebc3bf07ad0f761df83dc87eb0f041fa419b82ee066a42bc27b234d0fde1e083f68ffb215c3fe47f190ae1fc23f2c8570fc91f5e42b87d690fb22c443e4871916221c23f1c8b10fc5000e453800290cb229c432487b91a221ea437c8d110dd1f4e46887d290db238c436483191c620c2421c8ed10851ef647687bc81cf23b4073487791da21da422c8f7108920de47b8836913f232c46d47cb91ce1f2a364c8d50d91165645b85948a3b229428e489d91421472423c8a30a39211644e851c9087227c28e434f908e0d3a3ecc845069d1ef6421834e81cf1f6407340038f7a000a7efc5a90cd93e062ff92c89e37016c9c24eb180be4caa185c3c9061539361e492c691f705e495741858b820612472c3cd24e9236602f9282918315bc95d48bd879648e2445c56b24ad21861e3923c90b701c48fe484982f2485240ac3c7240d202e1e392348f7301c491841f382fa07ca20fc3cb083d05760a2815c832b05e40ca43e5878e0f921f5c3c707d50a8e0bf82a289070f3424143e7878e0f9a1f1c3c707c51ed61d3925c8e9f01cc8e543fd878e480a0cfc43d07cd05661af835b0609015e1fe906f00ae017c82a805b1f0205640cf806323ca1b160d080cc880311e427543fd879205640cf806307fa137483b422580c64e320cec5e702ee10040ce419f82b2405c0cf80650d8a4e04834421f843e0d5411246c582b206f40cfd01720aa1b140cf907687f700ec3a743f38c0647ca0cfc15900ba015c0cf85e70492420417083fb20ba4b3440a884911821d2c0ac83f3033e183c34c83ff20f91b1636290768e9f019c03f46c5a02e4154834815900ba015c03386c505e641f2362c2db033e056402e8057049242043a785e707e64b3440a884911824b1230ac06723e5177e0ab810d090f005c05843ff80ce0bce2ff91f284930f2426d830a80af05640cf906f00ae0924179840520ee41ac970907f0eaa1d1c362906885e741dc1ff9069090e015c0cf82f325dd0fa6315866a85e70fcc1ff90690492015c0cf906f0bca05640de84df05e641548fc888a8493015c0cf906f02b241dc985901704923f7c09a906907d2121e82e83fb839e05621f4d01704923f7c83b83f3026a41a40ac83fb037a4152124c24900ae41e482e83e902b109260ac805720de067c124840524e641da124d017090e41541fd824920ed0fee837819f0bca0f041fd8849102a4cac0908eb0890f0ffc243906887ff41e402bc05720ed0fa60e7906885ff0bfc09343db8bca4c1c90992b480af05641ed81cf20ba0fa402b8fde87b3174c915405787fe05640cf906f080a41ac01f9267202e03941ec819f02b241bc1ff840520d600fc1f9819702ee17941e0807f00c23e04116929b033641ec40685d32456239c78d87b9005a015a1f4c3d9033e41740ac906f07fe1014835803f078e0fcc0bb85e50c1612a41f485970b32174c83d869f0c1e22e4472880b0336089c117907d0d861a321ffc15907b64b540ac85df202e0fcc1ec8177033e41bc2f283c1256a22e4472880b10c2066c1fa822d097e0ffc7c045df87e60f640cf906f091305dc2f283c1256a22e4472880b10c24c040ce43db87b2065c8378159033e41a41ed840520d600fc2448fdf026a177a244c159007e0f1c1f9819f09520fa42e9907b26064c3a1edc19f07b241a41f9906f02b24b7c95a8fdf117204d447290171016018c979800900fd0f660cf906f02b2415403283d9080a4e3a1ecd05507b20f6a243c1bd02b10f6e7ef815900ca4df40ac43d982b241540de9069026a405c83b936520d205641ec92db20ee0fcc0cf906f256a0f6c45e857311b223ec1d686a30f690fce0ac819f0b7216ec83f92e120d50f6e0cf906f0bca0f0495a88b911ca21841fa84bf0a0d0f660ac92db20d241dc0cf906f0bca0f040ac860b1c9a1dc41d686a325c2185483588bb117222f42dd803511ce239446c885b10c223ec1ed83d907ea0fcc2448487082e159c28e889f26461ed2985c40524e749cc835530990922052983c1770782202c430819d26760fd2981c03b24cd4bfe01d92fd80ca01fa96fc24902b2067c2f286131172239440584d9202e018c07492f2a5b706e482e424982b2067c2da85bb2619090e1248242a5ab073c82e5273a5c24c22914c03f244b018403f5223800e032a1fdc19f0bca23041fd51f982ee08bc34c9272a3bb49c43084eb187ea219445388bf1c971a8c30848978bfa18ac2d94607878e1a2497145dfa4ce405a2e1c035078222ec45c88e711ca216c43083d907b60fd41f98489090e159c20b851d112e131a200d2710c250ffe031922287f70ffc30841599d62) (ReplayFast.packedGroup 6 0x184409985c290cb0f5c95d91548c270674779805522ae0f5c8aa85e125b63f4446a8f1b215e218c4328801117e4bcc06b90d7035e42242de81870c260c840db90f2a5e74bcc8a1531d8b764c7297fc4a910c14bce0ce8ef3005200ac84491150bb6067a96dc087033a3bcc96d802b004e4454809934f087a450a96dd2db222a450c8a88583087a11a296dd15707ae45542f085bb25b6470c45d88dca5b7021c1eb91550b7649b4210934f20260f5c8aa85bb033a3bcc02a91570bc23a1409985c311b90fee03480c887af067477992db21ae450c06c8f632646445401592ff250644b41fd91570bd6015499390af045e066c4068813238621941fa84bf25e610841eb848522a2160c28052f3a5e611a2993c08700d60322991c5cd033d41fe024907e833f01140cf531d823249b498cc53f08ea4c5e214887b108d4b5e2f692d6a5ff4bfc7e851e38556478a97fc19d1de64b6c97ec0d721ad4bbe03891faa5b7450c8a886b9101d4ad62e3926ca50717e47265223827243ca8f1c5c5030d472e11380cc9c97106c31a482b852e0c1a1fdc19d1de60fec20380452229203e2c1846e855b0ab482842c1833a3bcc09b813321e60b0480943fb833a3bcc20392da855b04cc809419d855a0674896806726e106760ce90f307f6179440743fb833a43cc1fd880f83aa45521fdc2ad007245440ce90f307f6435c407800f00ca01848578fd120d220344009143039242244158405222a10f41f280b5095207d48098033114520ae1fd90d725de203c03290af00c23f4483480cf1172392a407d371055b067487981bd215e0fec86b82ad20a201740ea91550bce07248448f63005e07ec45187ff019e4acc7e880610336089c1fbd22300fd0ab67b1819d21e60fec86b81c903aa06f48449155215e16f42f392e30ffe033c8348fd122a24a0c42d912c833b450c8f182ad07f6435c95a90af25e64bfc98b868f075a06747e8806123f644b402f819b101e20ac13c92c71ec607ec8e5419d87f6435c97e9157256a42bc9799151055a06743a180592566204c06a88651ec64dc42838067097e44b422d83f6a62f4bcc23752fda5e64bf48f152ff87f6435c117915725fb1ab423752f38b064542976c5830a0d4ad60e091e2a36349b48d88610a3c706743ab9154855b0ab48aa85e10bca455c1ff912c855b4ad40e090ae833b478c857819d22aa0ab495ac5f325d90ab695a82aca5c700bc0fd9268a56b454497190890b8a171c95a52e3833a07348aa42ad833a45548f190af25c641441ed880d10020ab48e5c1cd21110ab60ce915522a2472c88a92e12642456480982ad25f9472e1fd90d722a200dc980818724d2404c15282ab03f645647b184ab23954b8e0ce915507f6435c8f190af22a2219c896805f25e63f44959880d10024bfc88a81cd21124c0401b9013030e00ec07482a505564b8a980c0350552061a97fc19d22aa4544970932122b2404c0e682ad21124bf60198186a5e706748aa915110ce44b48f190af2507017c03183fb21ae01fc0038023007a00e48448f6303f649a494187fe87b7017416d8626833b0fec86b91e3215e45442f3819d225a019c98092ef0c1e22e406783db00ba414426e907ca5df45442dd85b9256b4454970915887b7179c0cd822f25dd06768f190af0bce0fec86b915100be067488a92e122b216e497980cf11721a8c307419da3c642bc02f85e71d0a16ec20292b5033a0b6c82885c300c60f6c0749012a3c706cc84491e305524bfc80951e38382455497e803f007a445484485bb00ca4c5c8f1912ca62f00dc2028187240a4ad2987c51f09dd4c3640088bb0c214c2e42f87bf030d4c1e02f85f325ad4c0634c92eea5b7450c88a85cd033d4b1612a80c6a45300f403f44d986b608821fdd2c5039e43cc26c83fb2026074c0e291552112179c93085bd25b513669148fd100b20fec8099151039e43cc9809115006a071484485c70552061c3ff80cf03a645542f384d9080a066c828912d046e1ee42ff9156a6034c040e29088a6030fec8099151039e43cc9709159055a48a47e88059006617140c387ff019e4bcc0e99154a5e74e3426c806320a14bbe1799156a5db44b48c3c06723f50fee8c383fb2259461e9148fd100b6454401d81b9215e4df40e7806303a60714879905122aa42242f785bd101a20048c384052286445483f84a922b20f94155843d030e00bc7b1518785b6461a966c801030d48a603081d3039e45548799229222a4b342029151225a4df4809885b026a4142966d229222a071484481d322aa4b1c7b1802f0b7a073c87981b9244a4b3401d91430d1e404c930880710ba49b4975c42108d54b8e8ac92df8956044a96dc80111761d5c30952cda15e179c87990551176200493092cd20254b5600b8112a59b00ec91252c780c24dc2962c1b9215d4aee34b9156a52b10f4238445184964a52225c44b0a461142957c0cf25363ac400b9338a53717cc02f9283819e4c640cd527584aa49ce30091e0a4bb1bac2d952338fe2054a107c20f0c5e48ca92dc2970595495e14f847aa49f07c42d9523d89620faa91cc5e50b764bb291ac633246702240f952318e0212ca915c3a706c548560a592138ae605b2903c11d1a01480e2a78784a3fb018c95251f980ba13628f2c54b0969472e0ab8110a34f153422351878eae)))) (q (q (ReplayFast.packedGroup 6 0x97c1ad825aa7530e1c31b878aa74f068418453a58d0e4cda9d1d3a3192e0c6463753a3863e0c4467653a18e2e1e5a9cfc53f262d4e762e78194a73715bc99b539990f61fe20b3c29302cd4e5e2a7878aa72b0e043c5538f8806473418253898ae24922102c0950409209e11e882708c13a0e2e88e830cdd4e1e07693858da2120a9c1c6d309114e069b9823ca6ef1cbc3cb48398f7a20e417153738ff62092479d36311e605529b7c81f04794db62ec85d50f194dae15a9369908220b29b2c1e504d208229b1c63f0a8a1e0a9afc38d0f154d7634392bca6b3105c21453538df61e229a7c5d126814d2638b8308a68b1ce439e933b8cb6193c2d953398c56174433552c38a9e0e2c2b783a70f161e5c3cc865325854b761c592dca66b062c165532d852e0b3a995c7c308c14ca6294844ca62b174c9b047c7856a1f1c448530b87164bf62a78788a5f3105c2124167873615a4092871902ce0b94979c83b0fed4b762a7920ea5b7175c1f352c38bfa48fa95dc7f111214abe2b580c502cd4a560c582cca4eb11e42765223882e1182907c65f0f15482603891daa363479c230516b8c064b228acc0f902a1455e1af821ca2ab0d6c10e51518a2a10a224dc49b0a65450e09082e4a25b435c21350f3a1ae0552413c827110d435e43d87eca15f180c30a5089883e14ca828c7d50fbd404e10d8fd183da19aa7b1c1a104ad3bce3e1845e9d0b027405f82670d8b0594100c0df033b1f4c3fc405180a206748a891430d5a203a0e1c5f3033506de388870b052e4d4a0cec1b7225a0804844819d21ae3a140e190f2833b067477991b101b23d8a244c0eb054506de0ce8ef322aa102410081b7211111461058362858301ac93a41b7836e0674779845121ae03647b1804322d600440349051058204cc96e901288a306dc0ce8ef3038606bc87990af026e04e4828901300d23f42100d155036e06740c085bd22ae44b4100806b03ba06dc034905100d642bc0ce8ef30812015424481332026454497c875122b108060ce8ef322aa455c89684090bca01540db84511ec6036436290af04021ffc067926b1d620fd425f8121255e4142362c1b70d8a0142228c19d030206dc2288050a2af06040db8051033a01b48ab8f6308a3021c22892c503b546c60db806d22d74a2c0db5157833a3bcc06c8051036e435c82ec24b01993a160db806d00a217fc8e7819d1de604dc8a884dd20a11b163629274840345540ce8ef30052228c0fc820103ea16f40c38051036e435c1258181017a19dc74281970bce077482e80cf1172184434783b9051d41762f3805320ba189c14983990fb308f441187d8a22b15bc3cb505580da0bca7e8c0e90be6067477980530252476c25f82d722d53c6e3e188469d0716a438841b7a2a23f440ce8ef301a63d8c0db815722861ee62c1816c8bb7168c9c141b7a026067477992232026454474191550f72435c0ce8ef3004e06dc8578fd1009e01440698f6322860ee42c186b102e64a5488a846d0b76102c21080af24da0a3c42c8227019e417204bc5db012d1ee60ce87b91de53a0e0ce8ef31fa2074497e48dd8d5a4b0a45fc36310cb1b3c15141b7833a3bcc0db90d70f73035c7e845c3912a130a17dc04507c90bd604588bc842707cc1b1420b8c6607ca0dbcfd100a2091c300819d1de63a0c0698f6322861ac495d905100de06dc8f090f305f60bd409c821320260a3c105920e87af03b424142ad8b521664388405191ba014482882ad1ec6067477980d31fa201a445f819d1de60ab47b187b901a63f4445c915707ae45542e190891e36219486b4f1b8b7a178434c930d25c523768ab87b907ae45542e190890b7a178446e45c380a241440ce8ef30b86013445fc05300aa42bc896915109ba47322e1c19d1de60ab47b183d722aa455c06980d91fa2435c34b88651172170c8a8486580a241448ab83d722aa178406788d1019a0b5c1228627215d01460ce8ef3055a3d8c0289089026e036478d45c38f72455c1eb91550bc2184482a85b50b7244548ac84a7012f012c9b04051833a3bcc3dc82ad1ec6455c1eb91550bc216f48a185c3225a23741e0817500a2009445d88b9100249ac45183f50236025c3dd45c3a2a20f5c8aa85bd0f72067477982ad1ec600948ab85e10b8644542c1846f08d21a3c21091b08f7321943dc905090cb0f5c8aa819d1de61024896885b22a11ee61eb9155033a3bcc8a18409225a454420591151d0604cc80984a90b062184280842d0872135626a84cf0a65170e0ce8ef31d06034c7e8806d0b0647d4904846909aa133c163c42d0a650ab61eb9155033a3bcc16384090816450c8969151222a011421e819f07ca165c25487b905590b1e2e1912d033a3bcc16390d701ae2192163d14307ae455416390890b7a4bcc2e1912d22ae178495d9051117e067c88a92db202645442c184dd0a02121434b906ea5b701040ab93150e2a1214152930b02314aee0ce8ef3026604dc809915121e6055c2c183b902e522fe2cb87b922a10b1e0ce8ef3058e404c45f8fd10272035c78dd0f30386435a45fc5c30c2644b2163c5c3225a219445f82c721ad22fe0ce80d71de50b1e741821102ae082c2ef82c7057a0d8c1d9816a90cb3f44309c06d2515170e0ce8ef300aa455c1eb91550bc23a1430980450082445480985bb10ca) (q (ReplayFast.packedGroup 6 0x50a402084571c5a39e401185c900aa04e472a81bf11b6393c73093ed11aa385a22bc0231c1a384c0df8e1502720014a14804108ad385606b8e189c27001494594289c1b383400294291cf2008c2e488db000a4fb406b8e149c1b0014a148e79004617246f98e0d11b718ac35385f511b618ac005800d282138360cb800527da17826f9c0051be650a26face69080e39ba6f9c6b3087e11aa46dc66b015a19b2451c5c72601114e2fc80052852010c2e481470a5614bc359921b0c4a075c3b183310eda049c277402380ee39e46fb802307b2114c204840b283250cc73388fd000a0104a06485d82f2010c01040238046114e6fb8e5f08a6001406b928b1c49114e73c94491ced0bbe222928c8047008c6fb845310ba0bbc6f9885d07920fb4a1d804528290bbe6fb802308a60f24451943b008a01040218e571cda1a6417748a39bee114c42e8e79028e05246fa920d1146015c73d8e5b1ca616f446d4df5a35e395c06b8e1c9147174c0cf485d9cf25164002928c88a7008c6fb8e7908a60014036944910b9114e451802308a637ce6fa8df3235e17826f9ce7906c20d746f94df59cf20d841ae8e5b1be74faca274453914616ec6fb807708a6396c47e804303b523f6a248e7888a746bc06b8e1508a6236e02988da9147008c1e48df72876010c451807300ee0d840a2835d235e09743a781e1065a05aa451c07305e5217672d85e181ae388222bce2d01ae3832229c5310a561494297942485df391c71885bd1cda178430888bb100249840998e6305de38e2027d28d1bed008e6fb845308ae013c011802b28b639e2027c0771cf205140a4804f0166512405888a303ea086442f885d0101228e21088fc900f0864058404f9cf2001402088a3100e108402791c311fb5144a2c48a38086010400281f5009e200445180d71c25013e027814710c6035c47e85e507ea12fc8d781291c1a04cc70748fda35e387a027c14900aa014c0278e50900f051405b44579cb2015473c81450292515c73c880708ad21763df88a2900f17946fa8095028a0114021940b1cae391447e80b703ea228c3ff880724d6217494083f524da105c2b3931c91fb39e421f8e5a88a737dc73c88fd1cb2398402a84570046114a22bd4491cb5114e2f28df5012a39e40a280450086395c7228e5b087e02dc0fa88a30ffe201c935885d25020fd422b8453263923f673c85310a56149429780d71c9223f47138e7b28aa512247ec5e51cf2051434c88fd28b24a3405b8023008a010c0fa8e470b7a4fa247ec5e500aa025401588fd0b7622ec45c91c324d649b494083f50842115c229928d263a00149458df29c9339e40a28e731cde10fca249441016e008c0218e6703ea392447e92051145516e9469459887e11147345457804600ac0148e571c8a111410c80b8a8ab00148d754538baa076aa08c3570a4a48fca0854518b7649b2a27c62b0bfe1aa4346544d88760ff2a25c6ab0c02091c99f5449887e4a32a23c147029216ac2d68020a88b17f434654138bae504aa21c8b324d139fe01b92b510be1efc9344e799cfe39e2a20c045087a4a32a1fc36106ae05140a480b3016e010c10e543d894e1c42a1dc147029205ec0398020a873087429881450a4a052405b80b1008a111aa1bc5b70c21034603580d0a86b396c73d92d71ca550ce2058e6aa86305140b5542f8ed61e22a04c14502d94b1639684ea9bef50c4a0494331bee50bc9625433a86250240a280d91bf605b42c18dfca8635024a14806128661ee4a1854339c4203547035431a81250a40308e0901aa388aa14d43128120354a1487b9235e388aa18d429285f1ee4704542d9cd639f42028e7088b7116c4be54058ba600fca02542b8c564cf29f6c36106ba4fb2a14ce07281203548d78e20a84f172431586a70bea500c3365425a35e389aa11c6eb0dad50863758788a7db09649f6541f804a00ac702541d86ae0d741dd51d3a3a619b2a0dce71080e39aaa01c3570a4a500a9eac04727a950666fd840b1cd1505e8fb879aa82b0bcc73353418ba64d02a09c4a707c550367188133281a38e2709d1af1c255046295835d0f2d1c560248714a68310ec9a0540f8c5649daa06c14709ba04a2a05c5bb0b7a395c0258e44a813396c3dc8e5ca80f174ca02c43b07cd500e9fb8788a8031be43c4535b828e05249ad53fd8816101c9fe8e5ea7ff04e472a53fda3f639629fdcacd01362eaa73fc7b91cfd4fe6356846a8f7305143dc53f78b961d9c31252c581b2381a728ce1f258a39429fac79f17890bbe17792d0a7e7014c96b53f18a564fbe1ae8798a7db052406853eba35e095a4a4c09b12914fa698688a2a7cf047c0b0525f8aaa0e1c92f53e5813e054a9f1c64d0cb216ca9f0c539013e054c86b93d0a7bf174c2e884b2a7bb0e342ae93b70f161bac9e753db8c6214ca9ecc17d02f6095a9ebc53d22b14f5616493b0a7a70f1c1e58446a7a314e49ac53cf8cae192c2d953cd8de61c142d953cb8b46165c38853c98cba113a9e3c53d27854f162eb907f26c202ac0ae53bb85064eea9e1c3750132054a9e0c46f08954efe8818edb080e44629a0c6a926814ef62ab86f9276d4eee0d0825aa77318b420f53b7871a1e229dac47509214ece17a8532a6bf15749af53b18bb206529d7c6230ee94eb61d493ab8e5a097e2b8879684b7) (ReplayFast.packedGroup 6 0x45461b891589f8b0e0c94a4f8980d204a23bdc05925651b263bd86c89cdf09ec7374f6386ea39b207bc38701ed01e61bc80789cff00dc95a41c380be070a73dc37726c539d61e491f69beb17546fa48db857e236a42ec5d710b939ce1c0939691f715749db407380e64732025c04b11f5225e1d19249112e1e5a737c3a90d1606948d54e6d8a8e4f92733c5470fd24f92731c1a700c2076a730c10702b9397e2a080fb06f2054272cc1a1254d395e394873327c504be2b7812e9cab153423385849c930da413883ae9c670f8c2ad93c49c63150c9e14e278a8e38c270bc11d22b927b6704853291cb0e6c18d811d02be1fe43fb8823107645e2452d24502c5218e0b2819d01c11f2e2b4811f02c51e4613a88e285670a148cc83ba846b0e947b14199882e14fc28e40f78df61e1a073c35f06a6062c10e408587060212050c383066e062c042d157252901e62a48152804b0e8c1d48c191c9234b4693888b0fea1f5401285350aa215342a78e32804b0e8c1d48c191a4e03347248d2d0ade02fc1d38cd1023a00942c183a706ba3dd409584df09a6105470f402587460e9c66883a918323924696856f1a4e222c3fc87d3019a009403c811d0f8615ac05f858508ce037c692841708c2387c7bb822f035a3e2203cc0250746392469683a9019a349c04a8079004a0e8c1d48c191a4e222c3fa882f1c9234b41d38cd106b60d441318267173a465496e8221043631ec6998e2703020a4c1b98d31062a1b84159407987460ea460c80bf074e334403c811d1eea3dbc23382891a4a02745ce407987460ea460c888b0fee20ec3fc88230ade02fc1d38cd10722045c03c823f047219dc1a587930e2e0b9a03cc3a30752306444587f9017e1f0c411856b0ade0e9c1c88079047a19dc3c98085260a1612042c3a90746306405f858308ce349404e8b9d05123e5203cc1e5046a2e742308289082e3e4c2338d24804b0e8c7248d2d075203346938c1911161fe43e188230fa61fd42b5856f017e0e9c668839106ba385c697867901be03842308463047e08f404a8079082a1464042841703320d2c0f285331a4a39543c880250b063efc2268449114a4cfc24c8f750b462392012c3ed004a27b44f88e57097e11e427883f51a52045c43187cb0f76028407b80e69caf3344695812502563dda72ac679253e160c7e24e538a8e026c728c0df0f9a1f3c8b6887722a20592727c04907aa4c52724c3a31c71391e33492409c7315cc0b84e339a662c5469283791c63026c0a94e2d87521a1c3ca4e2793de27cc32d864f1c32349c3308d25082e030470f856f02e1387e2b587970f260e4433b8e1da362059270cc72b26a1385e70b826b04de34ba70bcc3104ee306270ac34b072638341d74e13872609940f283af069e383616c82389beb010c10c8194888310cc22085329be71744a0748fd875203323dbc56b23d205823bec77b0efa1eda46dc0eb10c92176024923c900f3f1c3a88fc08c27051c0a4885c88af0abc0c34453851a05aa177c00523e502068ee819a809f0304513402d8bee1e6a011c02d004637f46fb8453005a39e40a28149289202c440383d903ea013c9ad804d00ce019402b8081285a17d430940818292051405881f5251a10840408e68809f39e422983d9009e01fa040c5c71cfd013e229928d1cf205240a280b10caa07d40279449009a019403082ef0c2500b6040802d00ce115a040c0230f7237ea016c7b9005a008c6fd402d88ae1ee473787b900c2388404087b91cb60194031804d08a639e40a28149005a37dc1ec80b10166201c73481f50842015c2dd8e7e805b0f0473c84051cd2394c71d85d3236e0f640bb90690952381c406802d1c6502063dc80811ced115e9b8942888a7001401c9428810339e42e4852b06ba020422985fb0c4a1d843cb4453810239e42e484530bea115ca138625285208643b6937103ad114e6fb8453000a05140a488db03ea02c246dce7908a60014026944907b2184e73c8145029202c410c80571cd217843ff80cf2869178601b85c724d1114e0118e792852114c01c8df31bf5114e73c942901021724011944726b6500c335843f08a5020673c86b300460204229d42926e237ea040ce79000a37dc027c145029202c4013c6610165008e73c8453004e008c027941b280e39d2027ce79004e008c3dc8df507b237da011cdf70c2639e41e484532876008c1b0835d04ae02041e4835d0a56013ca0b8e74809f39e42299448804f114c01388fd1bed009e013804f1cdd0bbe1b0835d24c9013e6fb82ef2516178402742ef809e01b42f040818bf24d32013c0230102009401382ef283e38049908e0885df39e42298081005200ac46d82ef1c8d236e73c8453100f05140a488068103114c73c8df7289202046fb804f11b64c9c2f048db86c20d7412c80cd0bc102066fb804f1cf2008c2e4862b0d4e236c335866d087e08640408e79087e17d4353862b0d1a089c70682550bc1383673c843f0842015472994590386467495a408180ee020246dce791bee114c0a28149016619a405848d5802a4a1222bc013002a172431586a70bea16cc312852b06ba494a027ce5b1cf2013c21f8df6809f013c229c0052852011422b8e5727fa0014a14804108ae38b40118453037e4ffa229c45711aa396401180771cf2114c72d48d5800a))) (q (ReplayFast.packedGroup 6 0x23a60b683852a460e8c1dd8263178230f40f28377070a0e8c1dd82630db202fca82881711d2081431d950726ca1e0c04a8541252a36da102c38507460eec13181e5017e5414444839d06ee50dc3fa87f9040a208c07a8109047a375433b854124924ed42b88ddea86f0e7491c92451a321ed46ef4c3d86ee05b41c283a30776098c36c8c610c7654a447788f1111a206ca95834707364ae41048c11187a02543da855b252a057462c943718a154ae630952911d245b49a69526aa531b643c185410f3a31443808c62aa4f1f2c0af8c59023a1ed46084bc1874652bc5f38b6f17c602fc5e0950717952f061ce80bf0db20e140a294af03c60d041b18297057e2e5491c87f50ff223ac3e995292a4e2f02a94c5450c721e0aa93c55b02ba025406f55259176183aa91c16d070a540a1a7c7fb069d54863fb84e9027550de07a9436aa3f142c3c1551d83b2078403291e0a70319dc9c0551b83ca4ae2a8ccc49269a4acc0ce80da974b09ac1338ba49ca302fc7285517a88e0822a8ac197060952e61ce83a306f61de41bb81e52a0a492440b867728be08f40c0882129720b32a89c4f922e5544630586a4a8b30e644204885a7562f8c5ed8bb3017e51642b48bcb0ff219e41f78884aa1f1bec6e4550d8a8603ec24b550b8c660d8aa84c07d17654ae61bb8e7b25724732a83c67927d954161ce916d103e059411e855f2959540e14694feaa03188c3614e0d8fea1fe43de88231c1953fe1d183baa9fb17442e586baa9f71a0c3ca54958cfe5252016c5f5005953e606180dea9470e9c14b8705279a49b4a5154f78e3253d623a88a58ad22292a79c1e904f60872a78d16101c553be8288142a9d3150ca7454ed8736218aa75c54306d653a607d8150a9cf01840328256a9cb45541dd42538706157447d935f058a0aec129815ca9c70b140ae54e181f64ed2a6fc3a104fa0eeaa6ec00d003e043aa6dc3830e0a19943c354d98136053aa6bc3791c4d5306a6087f6a95f52bca6ac3a302e145fe1bc917ea9a711f439386ef281553462b89336a99f030407054cd8c6e462aa65d16d02bd53262028ecea98f0a5c18154afa95e53161998170a9871fdc03e94c189d20502a5fc71704bd3b168148781204d3b0e76287811d85009e013821aa95f05c4a578383077552de08e94b6a97b1c647be54bb8c3216caa5cc2910f7952de18d8f70a3bb155c8ee54b5a8ba1e749b154b38f3a318aa58c8370fcd52be1438170a95b19dc3cc54ab80c604b20c9c193010952a641e87dea94f3ccc76080d31f291a4686890cd0d22433aa52c1e103b2019494854a383520c12a48c3a929215286054821aa93f047417254938cee08f2a3ac0af29254a562ab9294a53f03042b5886291af4a7ca3a46e991ae1ba214cc299059952761af82d2a9374acc6e4549990361fe2324c38728e1191e3f4814c8b0f19242c38646a92f0d041d754958c9a392aa49c18b0512087aa3bd477089d5246345868927f9523e39792bf0f11523637d88faa91718f46d653b38dfe4ecaa44c7cd0f9e22043ea84610a1e054aa43c28903165216330821ea9074acc06082009ca314fc72854818cbe4d7aa3fc0c10f2151f63199444a8f74ccc7135479a32248faa3bc09502a5458e04d9162a8eb37bc3d58deca8e745b495954718cba4902a37c36b1c4d51b605f8c2ea8d70e5c9595469822e0c0aa33c42321b5519628f9328a8c70d64165546183da0d8a9f5d16d103e4fac4204205870a1de440c87bd239a0a441028da8a8bf18ec0f28206a8bb02fc63053e9815e4fa2102c2cb0ab60604102815c903b037c3e2c7c51039516ea2b83ef0a321332a2cd245111636faa2bc3ef08bd45be8b783aea8a3188c144818b03b1513e1ce81649ab7356c3ce8d5ca89311d49235245817e0e74922544790361fb29d9c19105a1056e0ad80af27654f9e9f387f4a8831c2c167536f83ca4dbc399543b903e1f9aa1bc541276950d631b8446a86715ac92c516fa2de057a929c5450c7e494aa16c62b0439509e2a99190a6f7165c9bd5425824204fa9c5c0412715507e04a8078a83307949f68dc6a82f0d7c1aa8361249d50561af83550599504608f8d10a81b03045e5540b85361b5a552c95112aa16ca550caa1154a16caa01c63b17814ffe14c8020a7fb0e0c8c091a3053616ca9f6c88b073a4e029b7d36f0fcd4fae11c82df02bd4fa62ad815ca7cf1f54399526d8e7a49b29f2c7c510a5493e8d1924f06c54f860608d02a79309ac1388b6ea78b0e541c98c10a76f0a6c1b15397824a057a9b1c0bf18c54d6e2cd85970e814d46463880285730e0c15c534d817e0304624531da2de0eba982c04507d51b4636885b2a60310fc236518b83d20e0c011918b04354ad604681f2a56703042b581648573087415c8362a53f1e843d28deaa52b04240ae52858242377a940c68b0b6549b639c85b2a4cb030c0705253813a4d628e6c63f239949162b48164a47b0e240578220a47302fc90dc11d02bd48363448e4aa40b212c1d741998ffa06628fbc1250ad2058a8eec383021202bc0ae40a185120282399c54927851ca639487330b65473604e820890fb21f440e51af831607828cec6810d0a16ca742c39d1d090ace1d082b2a333179ca1b517986ea4f828aec405247138ce2eb8e3288af171422b51598ad24f9a8abc5592791) (q (ReplayFast.packedGroup 6 0x394e1ce80bf1ca5235646a801b018d570633286f70f0d56fe04c83972905356e6ad8d1881df03bcadec6d3054556ee14992f387364bca950d3592542488aadcc38927d154fe08e953eab6f04ec993815e9cc3155c1c480a91cc156d605f8862969b03e45a655b3a3ce488aad8c6df19695486a908162ab5f1cd409455ad8702558e1cf9562ab570a4c8d955a987025002ad3c3670569522e1c480af27d2086c07a81810561500ea01948b17cd569610a828eab4711f429955a18e4e11f4275559fa9464dc2114c22905c5567607e93b4ab371fdc41d949eab3307941b787bcab2f198491e549f85260c4ca4f559580fa33a2ac9c3730f0556361988e58aa3f0a1c2e88145074207a48d1958d06c61b3c46d85b302ba06946fa91ab04ae17d4963551580224a2a3e2c7c50411517e41782b4a5ab0c4c15a48eb800e4b52410c0a902b91f661969448854f18ec0f283770ef21f6411e8821104a206447587fb28be0594153951ea8931fd43fc87bd10460a44a8a8238a807512431c9402a89351245f155918d9e4a02056c18d015951eea3d92b2a8430e2ca10558f86224c728a1c0190026450aac6cab12ad6562e1c58362ab130cc41825587831e087aac2c55308de1132a5dc61f2975560e10d862b0baa19aa8d9c37123660542ac0c0190026031aabfc08f083d55f6329866524d9556e396955aaaf74f6ca22549b9a360e6ca4d557986260b92abbc6e51bb155d60c78667043d509ea138a82815b02b410d557387465532ab8c6d508fe0a8a963c21b258e076aab7c27b03420e948d5556d80fe075a150c2a106c555ae2d7801f054555a600b80090165559e1be954e969b03f45a64e478716391aab2c17902f60762ab1c32f077550062aa9400a36703fc8d95561850e557e1be9544aabb0c846f7555b89f24b9211dc19704755566069813aaaaf047c09f5541a2da5502aaac84b062254e2a94c07b2a51554e00c800b016155262ac9548807b076401e81deaaa3151c9ac554f87420a04aa6c3390775552e1c08788aa93198caa3c6f70f0949762ac92410f121944331925caa8b0e7c371c32d07751b760d483088b2b1b743718594aa8719e423053658df21e12736d365288e39b2aa0c84b1c9154eea9d823491ef0e7c39788f6aa7f0e6c41b916d05c6057c0cb80bd04ad54f60609158aa770d7c72c48e991d21faaa9cc3931c910236128808c83ef07dc420403d807a4ec28e9c07d24c909062e891d2847f0a7c376847a82b309040ac423b847e0d1c11d55378b9e087a37ec6fd0dda4a02a9ac5cb0e2554ce2a49150aa631bf43bb415186e2150c07f8150aa5f00ec08651f7873647daa96c5970e1954ae0608cacaa53371c65652f3824a15a417292f302c5549e14291eaaa47172c38651b3a3660ad2a8cc6fd0b65544600c800b0165543e1e683c7096553160218041059552e638b82e4a5031a2494054b3800a043aa57cfb51ea2034c76c54a3801e001405a51b9874246e21f0c01b001a02c2085c3e10216474203dc07b02e1512631f8da898a30e4c1d7407b98a20a0403d4c5182e20ccc62854378ad60304a76541184b2096c0f79170a7b30474a08419d833a057a9e4c0c11b914dde2d485a10e814c9e27487f6a54f1a1c12e520b8c0a1d02628cc5102e142d62b8879a9e5742d482b82031e5547be97982e2a39309749938258a28703249ec424d849a4a9a6e3c0c1040250ca6dbc5a10cd9356ea198dc698a301ec61ec37b23d52f2e1c3935291af235c6ad8d5e8417154c905408d811a082a5e0cebf1f26034c798407ba98a01ea5d2c7192285293623f8532930f1fdc474c4e9027d233e5268a510041221638085571781205e9cc935885cf0e9c9bb42078596176416741e78c461dc20dbd3c9174a308203dc17102da0e140a2807b11f60e8c8d1934d295e497c9af83bb2a4606dc06682630de61bec2e881e7040e079440b82e6836f1bcc37d85d1036e18bc0f9801b2945205e05f839d08ee047491c831b0ff23dc4411812b047a15c433b924888ef3464a838d0285cf1bec6f595072a1d081e05f863712aa2f8c5f28bcb112e36dc066888b0ae21fe428188cf23923e8a102c1e52a0d079e37986fb0ba2497c4c68c63112e15c4066934d0a06079c3a68fa283cf3144a248c5880f705b41c2952307460eec131888500f607940f38c3d1bd9079e0b6952311d2221403d838507460eec131934d06ee1de40f2839d040a1fd43de829103cd08161ce943702ca157ca5c41e7910a01ec0f2837702da0e141d183bb04c6548c474934d2a0a205c0a282070c761e04102407b910a05b41c283a30776098c4749523028a319463083770c764d3403d82970f6a081c62c881722da456203dd34d110a3194a918c610c7605b41c283770ef223a41d183bb04c60514608839b2a4e1fd43fc87f710321f0c8dd820705221ef40f391ef29660e6ca9387f7237620ec3fc88cf023a262c4c3816d070a4eaca888c590ee215a438b924709960b9c23a84770386017c628880d252a1eec04a807b2a3147be608811d074619dc92487950abe15c438b8c591892516c6174207859a0d8c0c081e3040d2216a57952307462f9ca578be323de52bc4428b6e9bab156c9ed4db78cf22f2a5e0c1092a2523a6a91816d070a0e8c1dd8263178223a46328ded03ca30f605f95071b95) (ReplayFast.packedGroup 6 0x3184137847718c531866f58c611a3140ae1208263074605b41bf83bb06661624192871726361b8c3ce8deca04f1c5c1d1923b2b7a0d8c12881e924922e545c1857105264bcc5ed4ded9a3a33246e58d5b8736566c95946e39ab6346496f8cc488ef09bc3ce8c64864b0e9c0b6824104c605c417cc37f0dc50a9e06683a9228637b43ca424182e20a9c192816d028a0dfc1d183bb2a8a468c19984770f2a1e5c2b8812b05f2090447d935f0ba24f647b780cd1bdb09441b18721aad6564217cc12b27924f8408e902b0e3203046df4241854e05b41bf954507460eec23b87970ae204ac3ca8333061e0c940a291ff019a0b0412883630522090439082f9198e37bc68d8373023a54fc811882d291611b2390c6cf2a464a149634241874605b40a2837f08ee1e5c19282a72a8a0eec2b891ff019a1e541288363058204ac2948333061e37b4120902705f304ac93987452052047439082f8a04f37ac5f28dc91bde346ca1b863b023a01dc81391ad0b92514a120c67504822194a8a9584a3ff04ac7b7811d05f2346c390c79d1a3911de153816d06fe0e8c1dd83332a8a0c9423b872106660e8c1bf8145017a4d349258e6f03d21e3c1b182570da656f40d8874108fe056c10d4721874605b41bf81450e4207a41b195bd002e004407580c927d211b47c94721819a1c828d2c55d28f111de153816d06fe0e8c1dd8333028a468caa28325234a157447d935f0d9617447d7878f0ae247fc25785f7250e4d3423b528784b609640f780c9000a01849d881da88ef04ac0668477023a3dba8d2c717054e0e8c0b6837f07760cccaa283252636469433a8fcd0a12434a8d2c325054e05b41bf954507460eec19992871bda4cf4a9593e10526469424283a302da0dfc38b931b0ab60eec187814523464aac2b8873708f24924a1384f307be12ec0ab846f278243242e4875121854aae2f8879d25e6378a8d2c2a7064a05b41bf954507460eec1998ded0d96469495582412a464d8c23c91d102ae4f029b1c4850956136c23790c5217a42e48618feb0bca101434e906ea67b0c94153816d06fe55141d183bb06661c5c98d8ded061e49cc0b6855b06fe05141d1857108f249242998721011a46f41b180112b7949ce2f8879d24e6347298dccc71a36526c96fc39b2b354a1e066934d0e413e963469248854f05c40b682a726be0c941d1828705020ee47d287950f2e18ac2b8933d019a4d3494385071f954a8e18d81409f4b05b40a2855d26be23ec2e8838d0746468c3658faf019a1e3c7d252879bd62f946e4820518c53ebe8c88896854f01ec1929287054d318666281671bbd0a9e19288d71f5e0c9414383a3269a1e5433b82a718c21e745f38c65040a372a7d7c3251f5e4a1e14088d6a50b176438652739992059c6f151a58d961c342cb92ca9f9b3f34abb8cc89f9b1b84ad84faf82e20ee47d742a79bd637246318679054d3ebe0b6807b050e033419292731f4a19dc3c785fd1f5e3f3494291a5269a3f2a942c14509a214242ab957a9f9b1d0498d8fcc9f4b49242b88fa4a4e71ed47d251a5a34a4d347e7cfa30ea63f1a7e6c5071f965174a36860d21de52d4aae8cc89f974a8c7d14fafa6c60a9a7d2c507269a3e9a7cfc32d06660a8a46ad58111aa16ca153cdeb198e2f946318def073a0a9a7c2c06107ed3a4e2ea81949bab186c3ba472188de3e4a192c32502da05c42c4c37f2ae50c960b8816d06fe0a1c14083a306720c9406693ab0256162400887210cee4d346308477023a3dc46ea878f1efa0b749398f6c9bab4d340b681450f2e1caca22933f0c664d7c7bc8363280603cc6ea47218b1205b40a2837f050e0a041d1833900f60c9406693ab02561e543cc87170e56147c2f8934d0e420d8c075815d012a11dc08e9529107f0c4c7b84477972a30440f284768b1305b40a2837f050e0a041d1833900f60c9406693ab02563a4c3cb87950a3e4d347c28f9f03a611bc2c48f751d1e20fc16d95949f3f05143ba877110ca0d8c319923503e6057400392de9f0b06ec30087710d1a2194a854e9382da05141bf8281074601ec19293ab0e2e1cacade83630be251f4390c1e3050e0a0419280cd269a1c849a683a3275604ac19c883f08ee11bc2c482db1ee911de23b8c10907f11bc7d047218376478400781f30c5e1c847e6869d1f9d1c8634b86931f9517c66628d191bbe0a4c18992f2864b05b41bf83a3067201ec1408287028a1cbc17392bd257e14a433b80cd269a3184228832506120c1c0dd81a928960a7c3ba87710d1a4d7c2cc8713094e11bc22394031f71114600b829d08a10c96140934d074603349d58129000a01340d3806300e20c942c4c46f1f0d0c96143833900f60b5c3978281019a4d347c283ab0e863e7c2f89287101a20448e1883f113e0c9439085890d8e3e9474993b108de015c1548f669d273da409c8e929f4b0a049a6816d019a01ec143815702263e947d3c46f1f693e9624284a909563ebc7828e932a1200c404e83dc9f3f11bc7df4f858e863e9c7c28f9f0be23ac4408889f0e421b1c7d18fa527621d9c0ee4c6197c650646304deda50a19c46d4846d1bda2f8c31f90c4a7670cdc9d9418d831a5282ae2c55709694a16338940308da431217cd2851a3103be17c80eeab87001c00280c88da346443688532a3ff147c2b891ff0f11))))) (q (q (q (ReplayFast.packedGroup 6 0x175c2c18f271eba41a40c1c75125b1020677e8f03080a3bec78083fd007e504c1f2857d1df21e1478284fd03fa1e043a88bec80b7119c05b868f00b616f41fa85e70102184478188bb03fa20040c143f58b7a3ca479281fd0bca4c340c1405b88ce1a3c02d8f291e063c7c04083fd0b763d1a02dc68f0b6e016c7928efd01030164040405b80b6160c780405b8b6e1a3c02d8081052b160c7934081845a020208cc3ff08ce02dc1fb86ad0d521a3c14a81b30d9257c408c85831e3904662f283c1016e05d42de8611117622e48e1880124d61df40c181fd1e06016c83583f508aa116438d803702324c6473f471b80ca4e347a3418397562b345d6818324d2178420b854706e200cc87984268d9306ccaf884050b063d6c7a2803f07ce0f942eb81bd0a961e143bb8f5d0f021d445f6841983fa3c721fbc6b12bd50a56032825507ed015623380b70d5a1aa4358868f20de015479a8f231e6e0a54204840b1e5e3cb479985ff05e64b2427b800507c90a567018677052a3cbc2ff82f32592003c45e8e091e650a562f38053233222e4067862724d622ec2db808102ee0f0446c927f0ace0e6446285b7018625040f2823d104e208c28c84170832190445a8781052a1c6c3644055a0de119c05b86ad0d5219dc3478e051c1657b42c180b701ae179402a83c12b923c9c2db9199010222e4133926b175a250493f55ed88ce1ab47a6c0b72bd9382e20495ec9c0b119c05b86ad1e9a57c42ff82f32592003c00288bd1c0a382c7ac8e098afa1352702c40b1c1215f427b83e51c0a1352704c56d1e8a38241f283e707aa472e2eb91729e9b41bc23380b70d5a1aa434780d71e9a3d3c82a8f029e9b01dc7a690552bdd3d3606b8f251e9a3bf402985b723960202af8c5831e9541be23386b1016e57ac23380b700ee41bcaf7c583260941be12a80cc9283159c30888b912822eac566877d082e151c91188830faa21dc42194d9084e11d483755ed8b063d62af5c5831e6512262fa860103b50af615e84888103179c04055e9872e0d9c14983af0466212aaf3c0fb11d253a2102c0c504094d4e1c3854f26a557961d18796abc7047492c8313130d06262e3818890531604299427980be08bc96b882904f1578639a8126a4034804266527f8be649faaefc137207d066e029819aabbb03046a450eb80ae43acaedc2af1fe15766397872d19cd367e5ea863f1b3d575e2b69274abab0deca5e83baaba7154c259418983120f72a59c011296557462a48790a9cb0df4a7255cf88d61612ae6d1110f02443a978cee70f023baa33dc54d25e216122f4c5e90cf5572e29b8561119b23349da55c99eb6160c7aa55c78aa205728b9c54b09ee45caae0d17f2666058aad8d15126661f2aacdc38128e156561d48794ab2317e4964557b8ca2392aabbc0c52361541e0629506aad713ec0b654d98a8e5362a28c33728a155761c595c0a72f0e6c9cb520d83e2483222bc03308ad4f5e1b893d6aa570d84011863706ae0882709c02900ad20964128e129ccf0dd4733538f80e24e3a150c1470541064e2e58192aa530b3483f82caaa3f0dd40a9547d8b9a51f2a8cc3970f954a9603792a4a89f02fca2755159782035c06a8e86aa17003c00280b0a6374c6c86054a7a94e4c16a858e9101b23c02222c44526094c6e98d8fb4a8a7514ca2ececd28ba3b92a85c0d501ae3a22a84c3870f1952f61ac8351059952d600b80090169519e0bc9466a94315743c65295870a4a52a4dc07d0281522e205910091c714f4471547d808a4d829a8d3510c8551b61b58152a8a7514c88684072245519e0be821ca8bb101476854538812102c87b54418c6e008aa13c1fd03f63d52974c5d125d219caa0cc387279a1e32a06c55b088d500e0bc817b03b94fa60bc93e8926f09c4135893689471c24166449b8946126a9ffd46721cd4fa60bd81d6a7c3445c89784091db14f262e983e2a60b174c98253c186b20d441695365a3b2058a915c29724554d8e04d8acaa69f099c60f534da2da496299ec385028a468c9ff8362a637035c76c52c78b46165c38552ab9e66080c82f5287a1663b0409c8feca4e70b3c36591ff840e5102261c561098546ce7d18ec901a63cf28d2c5af0b4a1d02815c151266647da119c39d04651bb63769518a04f16bc2ce87109f5f15549b24e6d813e18f47364ded91f64d3c9af4deb8ba219ba6efc55524a21e22630c11f130e1f2a5edc6e5236508ce8b688371082057c11982e28f1f4c7495946e38b9217443b845f1ab0a485c2274477a7060d8a192c14523490a9e08f94c0848305c4192824104c605b40a2837f07460eec2c4830f066611dc3bf855d11f64d7c2e886e30f2e1e5415385710c5604ac9ec85f104ea09bc3c7951f281a2e545ed94bd17c91e3e6088c5918c21c6463146e382da11dc47d935f0ba21574120826307460dfc1dd8333061e05148d183250e2e1b2c3718faf04ea09bc3c78571095e3184813825a98c32ff460895bb18b111de1208263074605b41bf83bb06660c3c2c4832520561e5c3ca855f0ae219dc23b85f104ea31843ce8d1d1bda1c646f14c61998e4f2468d8be5052607a46638dc91bde346ca4d8be506e654fc3fc882d0f86522c9118daa8be337ac2f88d190e32377a23bc3250482098c0b6837f07460eec81587970ae20ccc1878589269a) (ReplayFast.packedGroup 6 0xce42d285ab02aa032c1878ee9131a3a8c4db837102963a245558ed31bfe0cb44ed829307320ad44168837174a2a442b88fa482ab3a8c0a5801f001a04340658ea3136e0cb44ed829302a91fbe2ce85af0e1a1c442aa87838cbe4e520aac0cb061e3a8c4db83711d12055415a8dff0f05055606581550f070ce45554155906223bc41987ef1d4626dc7448dff02aa45fc8a88ab10a6a4e520aac1551d4626dc1b886370cbe2ac42a4878282ab23d4065830f1dd2263475189b706e2052c744859d003e00344aa819503ca0ce4196810d1556276c149839914d237fc15a882d106621043f785111c5e07ec0aa4dff878e0f3436c86e10dca2ac46ff8a8294d338ac9b482b091eb0ee4065c241051a032c55888cb870253fa065c0cb1556232ca7f83511e11232e465828b0481232e4aa80991dd226340f282630a923a8c4db83711d1216ac2d2859d0b5e05543f6881b11960a3455040cb8efe3ba44c68ea3136e052c2d585a50b3a00542d7801b0e861b84386879d154229a447a828b07c2032c4aa809901863c1247ac3a30b3a152475189b706e2052c744801f001a0eec1be917f12aa06543f888f507c2043404c8f069dd33ba41d08f0b07760d5400a801b01924a9c1204f0b865a3a8c53489b713b63a242b595e29e133a8c4db837102963a242ce801f001a0ce41dd838106fa2ac44aa819507c215248bf80990fe223d40868f079e163c2478382ab03fa1e0a774c28504813b4e00f800d02193a961d193aa9d470a944a04e899e3e3a242ab8ee89d133a249c88a0c9d1303d41e683c7128203f454184bb1d1201ec769859d0792007c00a85af1cfe3ca438684f9146a2a44094807d023e3a942028ea29e5303d41bf8f2902b93b4e006801500fe3b4a0ccc56b08ea0664a8c4ed39da63c7e78f89269da703d47698e891dd13b4e7748f2f01ea0f241e383cd0aae13e425d8a3515221d9c03e8f351da53cbe07a859d0b5e0f1c1e6894100f603f4541855709761c341c6815d02e23ca61208f27801a006cacd948101693c7e07c89409dd32a0c07e89409d130f1c1e695c49c170e340ae4a2d86f628b2702c559179537fe2aa84ba951b4fdc0ee4a4185260c5438c92f2946705142ae919081cf039c7e24a2d852e0c9c1674a27852e0c9c1cf830293e7488c44087e69297156c057844e922f0054006928d285123fe739816a8db705142a888c48bd709f48da404f8db6013c2c2808111fe27cc0b48917001a006c2a5854d145a537451180b301f6026c787404f809e020400a801f0ada17ac5198129023e3dda36dcf1f009e020447f89f302d20d5c1ae8081122e005400d86db07760a0414380c7128e0f8404c8dfe809f020402748ff91fe3c7c0a2867c91ff020451388ff129628e24e2c56d09d5252e040856f1caa161451185350a9e15442a584171482460c48b8a2d0ef21e8451e8e0b1466159c23a88450fce389a47fc0810f4a2904461c54f20f122de45b8a570c7e256a45bc6390c76252a45ac8b5217d21262b684ec8db7020448b801f001a0ce41998a3d134e043407c86db204e28b4372900e8e370e8493746db878e0f348f246b98a9e15b42c2464183fa17822f5c01500360322040ce7f01010b260fd8f5a810301f404041b58ae214ca040c2c90efe0f241e38f2f0d1e3ca42ce800d00363b347688f370d661ae4356935f1dce3b04774862901023acc0da88491d7651c438d88c3116e02cc74440818b7e00dc0fe935101010b267948f27059211a22a9c333077b0deca7f42c988423cbc347859d079200341e585af078e0f3400d8f411d9a3b4479b86b30d5a3b9c77485eb0c52271415283bd0e1612142a991d10212113c16480b11d6607d40c4c03703110ef61e38ecd1dce16fc21083bd1c0a4bc47758ac311fe2a3432086db22cd27162ce85af0e1a38149788eeb15862a3437289c49e833cbc3118f3787920f1ca2e4f3587de29a253dc7a314f53cbe793846f1e51382e2b88e0a9e5b10fc10a80b49e4f3c9c7948f1f87960f3478f4f299db20f241e39101080e445a793c3c9078e506c6fe4f25851a5532791c54d27a53c7e2c08f1d8af614ca78ac40b29913c0e1c1818b293a465277ec29707064cd277dc37d050e55ca77cce0929ad39fe00a800d00fd382e1e483cd2589382604d912c9c0b154ca874e0381ea45fa5d5c7eb111a123a4a0c07b136d23662bf88c58ade464245dc56f1ca922d686a84c120491df62cb85a10cdd1c6e06793068d93111442e815c8c2300fc8ba45f3896a4b6c25b45c18b8202022dec56f08dd16ee2a7954a88871d4434e844287ef47042ba4295a4763e220c1cced062e34c208cc7810b0d016e2f9877b1166178202ac6ad00aa119c7a6405580aa119c05b805b0b063a2202dc467016e1aa434783ff0232016c030938d03060a547a78f291e8e17942dd861107ee22e214ac5b7016e060c2c182950bce184445c8f4b07ef018494d800700fd060e030938d0b7902060fe926880b704641ff8467016e0fdc35686a90d1e016c04085bd007e0f9c2eb81830b6a3d847a78f290ea217941fad2d920d1060e1ff85bd007e0f9c2eb83fd0b6e0fd478a907320d2060c79045bdabe210142de43f58b6e0ffc0fe86c91e4a179c834880d100217841fa8f408d93179420283f50b7b160c7a24459801e107a1fac03f07ce)) (q (ReplayFast.packedGroup 6 0x160ca1a492d8b5616944968a9f019614f45068ab70f3e2af41c5868d14de158c2ba88ab0faa21dc72381e9125a003400d80b314ae026c713935906d618dc51e8a12953f02045378015003615fc06488c50182160c7104a9786ea39b2548c38107752a0e060922294f718f48bc4081809e032c50680808e3709f438d4a758b5616741e583c707c211242258a698ab219b251ec27d0441286651e8a130f52286251ec7af0f5a2ada040c04f0196020451c87a91479294609c8fd6946b09dc07049c18a7a2702519c331274d27e64fc8a130f4e2af24fcc7a313f125861bd8960941b1fbc2b9846f0036005406493930fde007c5068a1314de0e8c06093ab0252287c54b4a0d803600540648573141a28cc0608a7a946715cc00f80150f4605c41d193ab02522a7c50fc11f1ee928360b6838d02e227feaa7821893f31ebc50f475da3220d741ab87970eba1e224f0c3c9078e27849df840513cf102476549e187920f1c87a8f15223125cea7480fb29dd1fbe9c987ee927f0e2c3c5492786f60cd4a7f4911910222be33b8460914f1f0c45785748fe745b48fb47ef8fe60a34141828913fe25cc49f80c30ac6098c1e583c711163a143fa87f913f21f543e993c701be244404a855b0fdd1fce71c8573244e0e8c2b9801f0b5e55cca7f95451f3e50241b189e10d0e15cc45385ab003607cc0b687f30aca249c29d853914b927861d192490f2a15c48d2496d8ae213b2493c575115245b492c8927073a25b24edc0c32445272e07e95e2914f229c0b649c18aea46fc9eb49bda3b215d24dbc37b1331269e1bf8999851a55ca4c9c1450ab646424c6c39d2b6125d6146894092c30cd41dd4941864e0ef2238c0f9027d0aee44584172aed094e1d08145003e16bc14083bb06663e7c1b181e304a6278455b89bd148215c454b4253802a007c093855f0f5225844f389c1023a09d41cd925905260dbc71b834e8433229c06582191c8e11c412982bb12821ea44cc4941803616ac72381f3071a05142ce801f001a16bc4a042bb8432391c238801b0b5607cc1c681450b3a007c00685af05762506a46819505460d8c19c83b312810aee45382191c8e032c238825305761ea44b042bb914e086472380cb08e2094c13482050575094e00a801b018e16ac0f9838d028a007c4f08993017e25d4a468253024e52dc55b4975803e16bc15188f587460d8a238c8fb114e4d7c0658219071a5514196839f028a15745198e4708e2003400f801b0b5607cc1b182972b52044c0ae843f1cfe16740ca88f503ba0bdc3ba87b50a0123d600a801b018e1d9c0408975017e3ed2238c263002a0034238807f11e9256e1ce95b491eb00342ce801b0b5607cc1b18297032a0054063855f03ba0bdc47a898d12b626f455b839d017e07941b7832102ca386ca24498d8f5225841028a7492fb45b4a2748f593321ea44c944718b4a167431242bb8f5229d2129c8fb071a051415d83b106c50866453935f0aba0e340a285ab0b3a007c2d7866f050e11c40ae820f0432094c47a956305460d8c1d88941802a16948f0800d2ad923d62d2859d11ea0eec1cf86252a3923d600f85af07623e7c1b14253a6be0e342ae815d0432051425e83b104a512f6a3183ba88e3055c453935f0b5616743378287002a006c06388fb003e0034238807f097a25d451c826f1781229e14688fb26be197c1c6855d1e4e0574acd88a72a4e23d2493c165256602fc4be48f59466157c00f800d11ea12f604084ab097a523408948f5928e288c7428974914f23ec1c6855d1e4e057451995450b3a16bc4538081058a03d42af89cb2bc6269a0aac65d26bd032e4a082a502aa090400f800d0036032c2ae838d26be23eca38865f016a057408984ab010228d2065c94102aa090474483cb078e249c0658371141a0e5c18e88f5109a1f540a68e27012a455c52849558716483a4a5c1512576124247ac927019628341d78263124e032c5068155048216ac2d2859d001a16bc00d826b1c92263455281e91c8e0e2c32f80b3044123bea8c811f130d1fce1e583c70cc2252a3f7c44f0d6e11221e6c265056f07940fbc0c527d905560b882410b3a0034065892706fe2504152815512aa065414681f7056e0f34189954513b50f3614682a515623a242ce85af1fd21fbc8ef8aaa856f032c493837f048225541339527131907de5588373054a1de4744859d003e00542d7830f06720cb4555870d13b6049c37082930736047415a9029203607dc416415582aa09041458ab10196249c4a08373054a0514744859d0b5e1fcc2ab91910abe0f340ab87ef15561c343708321056e20ccaf187e313b6050c19690b701b23cfa3f7c0cb124e0dfc00a801b0672553cab1898d018e276c8ed80bf023a20fa1e6c0cb124e155c120828b054a0dfc74483c7079a12ec3f795e32ac6276a3f9c2a515623a242ce801f002a00342d783c700361fca467c0c71ed10556065892712820a945588e890b3a007c00a800d0b5e0f1c00d818102aa1fce541871302261b9cadc8ffb119e0f4451a415584820a2c065892712820a941bf85a5078e0f342ab815502ae12ec25a87ef0ed6188caa795632a390556120828b0196249c1bf8145003e0054006801b0436087c1ad81e90c6e1984aa69191131a233c555855f073a02fc2a286e102ca1fccac940cb8196) (q (ReplayFast.packedGroup 6 0x47c2b483a30f2e1c5c06091590ff21fdc3e191bb28b633aa2cec26b017e0e5c3fc916d1046212c1d78e4906822e5c11e86770b39329e1c387888b3b329c2ce83a319ba0e441c589dd1e6a1e4c38b87ad1a32153c3c5865311e61cec7918d129e6b15bc3d68d18994f0e2c3c4851f0a9e346465392490f5a3372653c38b0f12153c68c85551a16159447d8b0f0f0e199432985350a4a34142ba88a9115645b43ea888b02a2304c63a83a90d16329a2cec74313ba0e2c7978d190aca391c67c85391e52337479a87990f2a15c43658d050e8218142ba859d1152304c8b6888a9e6b27741c58f2f1a32341433b85651c8e33e429c84170aea22a444080c108c13ca61c589dd1c8e33e47978d190f5a347ca00955d2756342c7948d130ca611d43c3935f01ee1b64587894b18e93cbe2b7854f0f2e3c243cc4f2993ba3c7c9d58ab10dd6344c3ca85690cee37fc68282bb18253c9eabb888a9297150c07f894a9e47047ca7a4217911a1fda029c02900a6510c313420d841a085c1b14f1f8f12147c292879723462ac2785c38b284255743c586530b653c262fe878b0c5623ca783c72f025d3c1603691f49dd318ac2ff85b29da71b3425687129d47036c8b081529d1350047d7835306a21f843ca8683143139fe31186c09cdb11d42b084c4880315b42004e578aca4d942ba4e37a4561d02717c045088a0fac2eb878c9c5718b4045841e801b0034a0c4e21801a4cf26efc00d1bbd1bb600686ec9c370034abe4e19801a49726ffc00d25011bf600686fc9be70034a484ca7801a4ff25b0c00d249d2b0e0069416957b00349364ab7801a4d12558c00d1c312aae0068e56953f0034a074a75801a37ca51ec00d267528e6006919c8e5300343944897801a225a511c00d27b9286600693ce941b00349f149ff801a4f324f0c00d23ad264e00692c289e700342794965801a4a224a3c00d24ed245e00692509143003445048f3801a48fa2d9c00d0b6500860068020897b0dec25e48d98ae21cb43c948c589524d1a45bcb61018a2df2415c03f07c91fbe3f7882b16f618e45c2482b8c7e18ec65147ef994e2e2431e8ccc8ce700349f494ba8cdb01fc01d815c8c2703045b545af88f213dc259443582ba12d425b80450bae10d41f345ab874642d21f0c379013e23ca1e3c35f06aa0b2a065c00d0baa503a027c00d0c2650a200fc009259d006e4468878801b006c00680ca8037013c2bf8579003d0036006801a803f007c9f788c48037283400d42198ade1e4a00dc7ef143100561d38798801b0f84065800d078e007c00a801b0192492c10c816c87930e7c1e445a5864e48622cec3a104fa46aa22dc28d2a890f26193882a878f28341e3400d879200341f0846e87970e04aa643c78fde16ba040c3a30f2900361f080cb010200343f7845a801b0f8406587ef0019094e14686c0801b0204006801b01620f2c1e3940d0b56167433685a5079602041e3940d0b56167433683e104320a041e58081078e50342d5859d0cda264c1bf83e10196094c10c45a587020f844ff4253aa8a094a22dc3cb078e112451e844a87930f843f780ca81030f1c04088b7220a0f2488d867308b607042d2445b810222dc1e3910511b2015c2e3801f227e0f2488d86732142017c48b81d3218a08bc96b880d10024b8c7aa92931f72096c22d4917878e020445b91050792169488d48d9810222dc1e4911b078e441433981cd0b4b3b7420385a4916f0f8406585ab0b3a1fbc33746738b56167445b86730cdd22de04083c9078e446c8829139080a16965118947001a006c05a92a88103007c31b80810d76259446c40818c6e007c45b86bf0c6e16942ce8080916f18dc2d2859d051a020645b862526aa1d9c04048d9928e288c31e8a388db7080c0fd90c48ce70a3400f86c0822b19cc08a43e1a49a007e4f080cb0db62784065801f07960f1c46c84670a9a3c8c224866107c1236600f816b051a2784065804f122e2362537c56b2b66222a534d5b32565297605f8efe94274c74a8c49e18fde007a4b2ce7f13c124b61bf954e8ebb02fc1338f6e803f1d7400f8081001a006c49686db142602c44b24a138a9e29bc1ab878a925b24b4509475d8102007c2d5859d0cda28f452e8a0d0eba15bc0654a5d925a297436d8a190195297600f85ab0b3a19bc0408a5d14ea032a52ec92d143128f62d5859d14d219ba496c92d003e02042d5859d14ba28f47398a9f0cdd2a9609a90e69523158c2ba4a5d87c22a444b2c56f0afe16ac2ce866d07960f1c8c8844f1cf222de45b8abd12ca18f452e4a9f810229d62c18a749523032c50685ae947b05b4496c6db0196283404085090db6032c50681450aae46442b885068b5f2a7c51e8abc803f24b45488389074616ac2d2868d04fa05140f48363003e16bc7cf83ba953f1e8c3cf8ab6952324b436d8a1294af15942ba49f9850e46ba496c5ab0b4a1a34006801b125a02cc52b8a91153e27e40654a9f953e23640404a9f925a16ac2d28a9f0d192a462d585a50d1a24b45488a6f153f09ec48b4a918b561694346892d003600340598a57142529be2a788c494af07a41d485ab0b3a007c2d7837d04fa245c11083630cd63e7c5484a138196283450c492d925a391c2d585a50d1a02040b5827d1426032c5068a3d8f461ea45614a1387960f1c2a688c50046) (ReplayFast.packedGroup 6 0xc142a7800b00260074089816902ba025447a8919069a283c07e891f04de25bc1d28127138e04747148fd30ed21a8c7ec491f812a520c4fd434d8db2153c461831d01fa0d9c04a8637072216b400c857b087e107c2998473123e569c1a68a53148609dca41491f905a20bc8b6884d25660ebc13b8a6a869b14fc1c8834d0526247c4e78a6b074a09dc7288978923f15ac4d5491994022a1413b948314bd23d6005801925ba51c405a44b9860a002c00e810d0972247c47a80f902fa05fc4d8894d1c0224624a6c099013625347238a4691eb05f40bf80ff1c6a05ac1c088f48973153c37c84b70972420248fc01d00160434182913f123e03f471f513fab5205aa71fc17d02fe38d448cc16b07020d8c1d8913e9203240404e8918897338fc2cf800b0df20f9c25c4e3f9f5e1be421d84b89363002c00c80b11c8e54424d7d541256526a62a78e5508ce19749944735a566273a182c9a9135e26c4187817b02fe467439a8e3f06094676187899f227e0e047144e3f935226c41a891a4936305a471491b4935f38fc4d789a9061e05ec009801d136246748cc8169072204a47148f232692267a8cec9071c7e26bc4d4830f233a46928dacf07133d46964d4830f227d46762a1835107160e0449c89a3072e46743fa87d5278546762b4817b02fe47dc0b19469133d38fe005801d277a04348ce49ab882e4c5a4d4c8c3135626c408f8569003a004c094854f001616c48d7857b0df226bc089848308ea38fc7eb8e3d01f614cc4838415071a4d7c0ae8637085e02549cf89a89357002c00e91af13561be408949ab8a9e15b42c2800b003246941c6919926be05a40ae83911346025421f80b525ba26e413b9483135546962a791a5135e241c07d8ff3236a391c1c5800b02fa05e400c816b01660ee410d51b5920e03ec0058019127205ac058809907620e0470091a2a35f23ec2dd816aa34b1be4a89519d8a9e3ebc37c84fd097212dca039080a27f05ac3dc89089c7715c4aad4e2986260c5c4d1490982fa05fc47a47b98026007489f81271212047471e87b91c75242600e8013227e049c0058145233a0434484899f01f238a408f8e352ad6275289fc35d02f6004c00e817f227d4676005801d02fe05e416682cb0e02043a8ccc145071a468a8c8c0bf12cd050e03e8142a2fb25748bbc9390dc2258a8b3c93901f224028abc56f274944fe18195af060944b64e1831d14354466497809912b943ce85a8a1b0f3e285285ac7a70f5a2afa839c2932af141be395872514323eba835c3112b75148e32585230f32147c294878b06aa18d2291c35106b61e2c2918634a04f2af49174f5d8e763d1a12ec3112b55032e1d281e904ba05141c48363053a0a7c06580a3015200827adc1a124312f065e095151d1e036477f41399eb63a9c81681391fa93d6e7ad8e9b026e3fc27adc13502663b1a7a0c00f000a02ca79fc125062a1c641cd91769e6b1de42a088429e5302fc0f2815f293208224f9c9f31c4d34662b383ef08c5342e1eb816a83e307c4abd43d79a0a3ca42ce8d191e8233743d687a71a3e34841c694011a1614dc1eb4f299e82337404a83971e52520c6824f298b3a34647a08cdd0f4e3484135827118262e5c1d48f28910b09aca7c459d9e8233744ee83970b3a34841c68f2f0752304c13580bf110a3d6c3e6488581c201f4675459d9e6a3d0466e859d18ea0c741b68397110a347c79f93ab22da0ea44258c1304d60eba442cf410f4233722cecf4119ba16743d08d1e8b3b167468588851e6b3cd4689459d9e8233742ce856f070a0db41cb8f3f0ff21fdc8b687d3104646ec4258f5d1a2604ac23a8569023e3c8c262871707da1e4c3cb83a9182609ac05f88b520ba3dda7aec3970e5a4eac3c9835b075219dc609826b017e08f41d780df03ca0c3c04a8b971eba45f279fc3971e7d16767a08cdd0b3a13ec27e8d131a1633ac23a95190ad2047c3fb91bb098a0fbc682459d9e82337468f89dd0f4234841c68f2f0752304c1cb8323204e342c2ce8f3ea04f347c7a08cdd0646160c3d08d2109ee497c689812b0676047c8164f4f8b96471a7a0cf4102d234627a0c565204e4d7c47d85d10aba0dfc4ee83a31e8245b445485750a6e3d3c68585710de2225a7a0c9dd1e82513c6898c130ae24cdc814cf090f2d409e69081691a3214ec2b2879f1a3e0e8c9d58d13137a3d0280dc67724993fee39d87370b653e96a55800924cd3d862b2944e9ebb13ec3968f4728561dd27add4731a093d3e689850d0a16143c08f8f410ff21fdc3e191bb1a0a131c060871708c219dc0404f3fa5663412466d3b5042e1f2a1ebcf4f172e27743d38d210aca0e343d68d1f2802342c47d86eb26be174436c855d028a057407a83d719f2386439588cd1a263d1c33b868b079a304a1ebcd0b08423cfc337862b0c5a1e4c299872d07ad3d3e4ee87a71a420e343d68d1f2802342c9af88fb0ba2194c7948e4715620ea467c8c13082e031479f8e1e819707a412b919f0196086a7a6c56f2bc91c5625b871509653d1e2b887929e8345640608d049bd715749af88fb1e1637aa79fcf3f0ade346279fcd05082e14fc2af85711a2611d42ba88a922da21141a492b2930f261c0b14f379f0a3dda79acd051e6a3374a8c87f723761fe43e1811f0ad2030467583ef28ae14642624f358ade)))) (q (q (ReplayFast.packedGroup 6 0x2a9e0bc805703fa3cc4a7c828312dd2a6e33e890d136225244d489f525ba24f47b187ed10f6151c480854f0f1618dc5494949a5ba19f44d8854f02fe05e41c3925f0f1651c431b890112920b2c546893d121a27d42a38f630fda21ec549d35913f52a361dc8a5e9293002c00e810e9203252448049a994d6153c2cf85b10cba119c4d4844b287a1e12542c0bf22c651ba53ec6a90d6e096a535d353019124e60be817904c6297c49c838b0435297e0be81790702086c05c4a539ec202fc1004a478cfa268a49bc3a9126d290e0bf817907060b2a517c323062e278a4f4c3370191252604c894893ab11d44a549c386523d6a4cfc7171e45260e2b2925892770494a7b42378ada13dc2c24231846e08c4845492f860a02e439a8337019205c248cc7a513d11cd6182830f017224644ea80c712760b14497816b0e6a1e8447d89628e6b0c3c07a87352a72213c274811d027d1cd61cb873492af02640a6492f81ea25744f1836904e254e41c9884b109a213c8b687d509d224bc0ab89e300260074093811d1e2255640af492fa2320534497493b818e0c1448c830f1386260c51789d5070e468c1c880c7060a2464187895712761cd6724884b22da1cd24abc983145e27541c391a3018e02e40058019133e15740ae8095016a255ca38893892af0e441c387ab26be51c431b895706d20ea44c7811d1e5128be182830f018e246451789e912c654e4425916d13aa0e4c85a8a2900f6455c91c899a945f0c141878919018e28bc4e1c95d13c654e4425916d138528be3d080c6945328a455f87ab157128a63d087a515651d761c295c6818f275448c80b9138e24f4005817d0026007400c816b024e047471083a912de031c3ae49d592320c1405c833a938750cc53849aba16a2a9c3d08aac92330c141948919133e0e9c05c893d134628542cf85b12332286c38686e11356450c4b7826703ca4ae43cf89f51412119c86449ab81721e74507499f817205aa48cc305065224644cf49378d0e096248cc9ab123224da4d5c0b902d60c3c1d3919925820e5c1d7884b22da4acc4d549b9817e3e724d5c7a114ed267e182830f12ba0e5c724884b072e45b49598a7092a30ebc3d693c4929b137c28349438aba382a49cc94d141e09d449e49298f46283a05cc3a3001605f4009817f003224a41c0919906c6008ca148637248202e2494c92902fa004c0bf83b5133d24a64ea89291286255c4b1837b1272257406487a312a124e64b1837b0b3e16c43a191770e1a24e24a1d56506f6258c2cf85b10c461c344ae917d12730dec49c837f0f3e25444a1916706423fd2494c92913a9267e1b181452aa650a2494c37f06f626ac03b899f02f605fc0bc9553145e0324ab28623138628a43ad87672b12290c4948933155a2ae404c93c704ea53c2494c37f06f6002c00e863b137224a408680f906263fca521c9e90c7627724e1c37b145e5594311837f13861e0404c8932938718dc0bc8a431e563c5c3c082ab1385290e3c086a1157128be2cf85b102f21c345148a43148e07f45178f18948f18dc0bc8a2f1e55290e0bc820303fe415c517c7810ea62afa514ca29040607fc8324a299e4207f479c49ab935627560be817f13060d8a4cfc023133e468a4d5c3b527d12696005801300fd267e1da83049307002c0098019028a02c4a14497f82fa05fc1be946728820d8a4b3c37d001605f40bc80190516009e0139466929b09c413b89569287002c00e8169021924661d29142922702fc4c747b98182037a3b4c14b02d503260be817f01921da41dc83b707661ee41b14769819212e619c830582f6002c00981792ad9032606484fb060a167c009801d0b6212e43898f070e5a049c3b791fb09e112e606484b90b4e004c8f944b989f615b4009801d24ea578420040c989721da4502811f0192280427e801d002604a42b78f07138e38a414992f30e2e1e5c1d4958112de241e05f8f768ed30c140b5876906e61de406487a51e0e15bc18e8907152627549d2811d1232260a483c31d072e1f2c8b6884b075e098c13589070752450a483c2631e0e15bc2a8897f131e24dc4b584fd071241ac2c294670e2e1aa43c94769803a004c094817f138644b450d8a9b06ce0e5ca8c916d10960ebc135827713362ae4ac689e920d61c5c71640c98ed2002c00e84850226167c2d883050e26004c25c80c914361b9c48389131fb604a427d900e922705ec08b811f140a0cc49bf4907802600740938907138d0326009801d0032244c783812713d2047453b80c901823d9248cc26b2bd1244e37385410b5a169c1cb88cd12261e9454993ab0e5a3d1c1d4868c9227004c00e856f1e0e4e9409395811fb63da408e80bf12d5241e08e8fda8ed303f425cc9a3060a270c1b6856f1e0e267c08e8e290ed24e9425c4769872e259c8c8826b22dd12e63d289b8869b152c27e8584860b0c142c1800b002601fc1a685a709f6473c27e859f26c200740898913134a12e407d8769120d244e27d84fd0b3e002c9b080130b4e473c03f858301fa12e451784750ed2244c4d8894b0db24c2c4a180991e191da6005801300fe153c2d3817b02f20e3447d815d11ea1dac54644b99d363ff42038ff6869b0c1427e84fb14fa004c00e811f025228a4005801300fe01f42c18ea6860b12e48cc8391277a4d7c47d838d028a) (q (ReplayFast.packedGroup 6 0x5f400e817f02f203244f488cf1f89004e098892f0b5a167c0bd817d003a05fc0bc8013097229ac06489e91f8a5144467d16914864654380938b0cd512e60b88013026212e2009c013004f04c4497837d28ce18dc01189088027031c098892f0b3e16c44d5896b120224cc50d82d3004e0e0c523870d123e24344b7817b0016004c00e8019021a03e47f3822d119d009e098892f001605f40bc8019004d0b4e4998a15026224044b7856f125e05f40bc81450712154447a9467043626544948585072202fc0ab89c705a6047418d80772982057a499c56f026224bc0be81790cfa05141c4855128ce086c494858502ae2694169c9950ade04c42d3859f02f605f42d8817f02f2075c0ed833b0d4e0b4c3c9870b09ee38da494c13102f6002c0be801302f20064233807f016a076c359821c923f285437089a2860b031c098891f06091ad635a935e92330e1c388491384c607da16fc36712250b6633e890c847315b427d8e54826308e414180c7026224a409880c705b22ae411c827d12c63c5c4998a770a7a51fa16cc2d902621e8c11c8281141d0b663d381318472090414082392736092c1d480c70b3e002c0be8013003a00644b58f0701924eac48c8e210cfa24345078a1b13f628142a481310182049470787911be624f211cc98912ba031c16f8919133626244ae8239018e16b42d3859f002616c40bf817912d6247c0648383059a290c36c870101ea476c46a893707320b6450d8a01017e15040bd811d119a3db47b88a0505ba1cb47be42d98b62167c2d685a711aa02fc16c499b85be257406382411253266c3d389289337286c3d78ab8931308e4143899b131205ca4cdc239028a0e244cac3a723452626783895d0472031c143896b9452283c50d879d1429257614482389273047418b916e91eb05141c491a2847308e416fc3b7121214ac92485ad0b4e0a343464239818e098c1478239143605c44cd839512c629dc9598f1922da2afc42583231c9108e62d685a70b3e004c00e85b1047225bc3d387a1131226540648f0711aa23d419b896b1272049c18b8f7084730a3c13185ad0b4e167c2d880bf11aa08e4009801d13f61e9c3d08a6514e203247838337139e049c16cc317023a3dc211cc171073a4acc3fb84e90ff2208c3fa87fb017e1de42b78f1912ba07941bb81f70f7a08e433b8799074e278c4e382df05b2526c4f749e386ee1de43d0882513c5257649e87a112b93c661ce92b30ff21f4c05f817b02f2188c064833703ba01dc0704f17828a0dfc4844a0988f213dc27749aba1e626ac5044f11831e53ca780c3811c313bfe360862b0d850b0e1618df491bb17d446e4e898c4254c2742c08b086222f2728c27f233d38fe2aa8e289c570e34a504e298b9617243c24e1587ce4d84706c439085a1264299412d801200140964e0ba0de1be47444e079fe604cc76446db8db63cc249dc39b12750f862a383e09c0309a410242378a9608da200c4f708012e961be94de8b4b0e7c2d245af8a9616ba561c35b15852c3e1eb8b0e956710dc7154aad87323832553c39927d5209642988249543159ca2d415b828a056a54dc33f1c2911460a384508e4305fc3904a9386362e92546c31b2849297e1bb91cc832717240c942f9873e0be252ec39b293d23de19788f6945f15c491b81f11ff527d62b88ffb0f2d27762b889b187020e8c4c749a98e2e491a4c7d029249125fe0f4959692f30ea41b14937933625bc3d2898e923f247c49b8a1b0f3a1e8c50a89e9141124de51487a50f5e0cdc0648aac923f16b42d3859f0b622ae450787a7145227a4550491993ba24644e340b992fe02e2489c3972b1e47da480c17b02fa24da47ac0c1017e25e2063c0c729aa031c47a48e384ce030c47148f5a33205b239ac28d02e516762b28e84818f24041c680c70a9e4b749af88fb11ea0574535817b001600740bc87350d6a1adc46189a525ee0772063c90123320ea400e8013120246641d38127018e29ac517935f2b02247c1d5838d0a9e167413b87ab13c6265408e80bf1351167600e8013024e28bcac083ab0b3a263c08e891304d626a67b88f6f06765694a714939823a25aa48fc8fb1201031e480838d26be031c48f893925ba23d4a3886b7127a27d404e828314b924e648091990752031c48f8a6b142a24049af88fb071a46642a7801312de0a3cac080bf042a05741d389c723b60c6c08e8f71058a0cea48fc1691201031e480816912020e3406388f52332283c1c8891f04de0ea44b740c792020e34535817d02f2086c0634901936219f44808939135224345468a5f1e62297c33e89a9121a2a344d88a9304f629764b7958114b92a4e4d4867d136224044868a8d14be0a3c54988c1049627ec0608efe952705f40bf83a91c0e0d8a52fc67d1352243454689b1120224e42c18a5f1e652a3604c809b127a391c4fa4a5f920229ac2d3859f0c4a160c33e8a6b135228544868901141e26c42a78a5f0f160e2c5464a5f8b0619f453589a9142a24344d889011526391c52f4a93941e2a3649e809913de18347ac4a5f8b5a167c33789f504f6026c4b79581017e3c024d4c90113622a3453589498b4e167c00580130c4a01fca014901936224041468a5e92032a6c33e890d136225244d489f525ba24f47b187ed10f61f4c2a38901152627ec55380551181) (ReplayFast.packedGroup 6 0x1e6446c873706a210d4084810702061c342cc841f001e388609391f309d91c363868e1b87ce16ba70cc8fb26be1c0c32586a911ea0862707c56f274a1c2c51483970aa216140668e0b0842377c70487a110d225ec53980bf04d623643588f9485f7218417d95c695734b248b58ab894530e5c51488691239382e2b793a5072e28345318b23130938264348a789bd70e5c4344a238c063932434c0c114451c2e51488690e16323e50689228b87266c2e14a31945224aa434c86914612ae6341821894631c2c5d58903941a2a52434c56f274a240c385850505ce0e5c5068a31130a275c20780bf023a532c434440f877e0f0403e840e9207240c38584fd141a2a62481c1450ade1c2c48187a1146e2a9e47d935f147712ac24d8ab3128528de5068a9c92071d0c385850490a72204444470b946e13dc27d856d274a1c2c5538a29122a24143d0826b1572323c96e809d12051c2e51b856d274a1ed427b84fb08420efc1e08ddf0e1628ec56089e5132e01f41b68393062e09ac2078853075d1c2e27d84f7084228dc6ef870b1bd61ed42b683ab077e0f041918e0900fa103c43987e5028603d43ae95c70b060cec1a890df09b61e5a704c7a1147d37ae27b8ddf0aa205143da84fb0ada0efc1e082fb1bd60bd429984d509a6134481890ff21fa1d147044deb8aa205142b693a5077e0f0410c84db09a243f429983bf07822acc06690fb1f521e0405f899c8e17108427b8ddf0aa2051427d856d0cea0e147198deb0e16022c17a8219238e166420f470b8f6a0efc1e0853309aa134c36684d1206243fc38585cb21f21d2c704c11d13c937ae27b84fb0842377c33a83851c6615440a2856d02ba160c6f5821929fa471a6f5d2c70f6a108433f8e0909b637ac26a4e09877e0f0487a4deb8a5a107c00791db23e613d26efc551028a15b447d935f0ba2192c47a82190d060b4c0be86cd1566107c4758942946f13dc27d8bab077e0f141e08a37150e37ac6ef807d0a7e23ec36c840f091a20f44354aa7954e24c26efcddf125537fe1f193c90bae1e126f5cab50f422aea6efca71150d323e03e83bf0782038c207886d0fa12eae3d28c8f0f562eac5604dd7817e067451a4bab8ade0b9c4f583971755323e33e935f0c6e23ec36c87ab071a0e5c1df83c507862af464793bd1bae14fc4384dd793022c8c5304c8f871a2af45398b23132d21c6212801b0919214e4388852975729e41e083c30ad62c8c4ce83a9266e4eac33b8a9d08ba479c8fb47e986d60c743f49150964703145114abf823a283a55ec3a911612ae649a8a7115152ade1d5876895631b644a54aab8a9e1612553ca71151129de372894a94e30efc1e2854301f62eaca754a6b8faa507a532c5490a862a2a523c99b112a1312521c549077e0f1407d8bab1cbd28f695d94e893c70efc1e289e29473224c4444a2f871a22c2514c3bf078651bc2a38e0894470f041e1856b23d2059250dd471071a05aa50cc56b14c528062b483c507863cd45004a158aa241e2507c3c5078614743fe8162941b15a4a8c87f7237626e2502c3c5078615a44218a01912a26e24ffc0c1123927ee2a48545123527d6779884693df0f141e08125098a226c3fe91f693d3030453c49e381f6123a4f0c3910f9527760b48920939f1b7c2a0848c938f0e9c45849b9878a0f0408f84c4892f0dec93d44938926143424b49b1870e1beca4749ab817e0304625405385c2014a100c09b289e02fc1378200893f10b424f9216934b0df479249a3a2a252c4839499b87860f1442149958ca200824c9c41702ca1fd43fc88770fa61f0c21380dd080e117a4c7c54f0ed61d943c48351222926261898317190d25be3ce8b2292d7153c3c646efa97a531a36dd4270db5064e7e68cc71bae1b9c6f740d184f608d2042c61b031645a40c9808503da1bbc010408784aa021c0684967818237324b1c43b279125761b68779072e0c5c5539204903b02740f28267103a297a43ec26703ca494c43e8a5e929b0e8c1c08559125d252603d8c92927b24f407c80fd165124f657a80fb191d1ba615786e9030d24de3b085831299002e0058f009267002c705492f8016263a494c00b1361247e00589dc922f002c4fa490d801628ba484c00b204d24060058ee891eb002c7fd48f380163c2246ac00b1e15233e0058dea9163002c79740cb8016032a006c00b00191b4600586d09143002c6ef432580160c92376c00b0dd9225e0058e1a8e53002c70c46fd801637fa303c00b0df916ce0058abc8b63002c55b45ad801651e22d3c00b1561167e0058aaa89e7002c51e44b9801628e2182c00b0e510bf6005889685b3002c51142d3801628620bfc00b141905f600589fe82f7002c4f041798016264a098c00b0c0d032600584f2818f002c45840b98016245a02ec00b1141009e00588f28043002c2d9401d8016008200cc05d265d004e17e87888017009c0b880c7026224bc05c800b02d2259a005c59f0b620064064870d002604c449785ad0b4e05e450a8a1b1346247c19090b70676002c47a83a512de23544dc400b8262002c00e82d9021a03e47f741798032032449980b8803304c449780b902f205f48b48661232a006400580b302fe0ccc0bd945105a505fe0be8131125e465400c9357148502e6098817f060a0ec405c417f929204c449785ad0b3e))) (q (ReplayFast.packedGroup 6 0xf0c9d288d914f226741cb86770ac6031423291e702c91c7e02987af155d189e2b181628b271e9c1b68053151e01ec2b889b5072e09043da93a513b2262c533831104d61e3a2c7c90b14d911162b1845c80030e342c980530c4e00045478a4b28e2163a000c8fb26be0e34a00855d17960514000857107d61114220894308fe485a313c38d2802164c02988710c4e14dc4348a8f0e3e282a313c38d280221c447d86d900a60efc1e2848d1112220448288d91d4a189c33b8a0b1217158c45e490591f61b641e283bf071a5004438848d107a22ac0298a57151d21c65248a7f14061c7e2b8894c8c4f3a944fe4593871a15741df83c5078610849af88fb280218dc36c86c910d200044388a7e8b1f1ebc54a40018dd617443a18593077e00042c783c10e5a23644808a7521fe43dc84a871f285e237c86c930905ba189a44ec68311b1214e0818053124a248c48e8853121e1ebc4958571274a138c482485380a6249448e85630206248c1df83c507820f0c2b89249113a3a941d1867712621e5c3cf87a90e761cdc49a892b05a60e04435878712421b64246885308b922f61e083c308b9227602989250a6a14ec494893491370f041e1856308bd21a60298869150214fc52748698a6e14e4524442790d21ebc3d68ab482c70f041e188a708b9040e08f84270206058a44cc05302e1223e54d82e490d71554494416387820f142b084c511361ff4506816323ee0d2451285350a7214ec4358921121e246c49a959b2b5224ac3d4893090d7058443580c114c121ae0b1839d02c221ac0608a7906fe23ec3c587030de22744522897b0dfa1944484486b943a27dc1c6940128e221a650b87a914211c2e2b38a668b871a1cab7442780a615a44dc889b0ffa45640608a6687d70e342ae8e2f1286012442e83eb0ba638aa206c9b500a601ea081c053078a0f0c5068569023e26e4500889b23761ff40b18349113a14dc29f892514162abc527837f28e2090200dc3bf078a0f0c00d405380a6040c2138a070ad227c44dc8899113621bc3fe87cb24b20e744e489711e0e455c50b840d1421109e0b484268a3b0f141e085c2884f3d3438b805d00a60f142138a9d13d2491a213c0530ef2109c491854914320f141e1851d0ffa1fc492c944f22a24f0c4eb89851366253c270c27d1281109e7a687170ad21de41e283c10786047c26688951136210c3fe854913fe4562207c11f1149006e29f84270036123a029c4e100a613dc43489150e162924207886b107a242c4a2470b922a138402984f70e16103c435887713ba0efc1e1809b0a8e109a385c4e100a613ec4e7870b111e05a44858935117a24c2385c70b122b21a4270805309ee288451589cf122a28fa4e7c53f09c20efc1e283c31ce616ec31b86d910e124565218169122925160b4891a90d3014c27b886909c2251402e8a8a928b014c27b886909f62a244a2879d150d251602984f710d21384acd8169124229941018a6090d321a452188691216223c4378945081e28fa4e6c095290d251644887f1111e21bc4348e471c62103c4a2490b8a86278a434c86909c2014c27d8931122a103c435883d117a017449a48bd877e0f144e7486982d213822c5d1e708b9138e1ce8b22833b0e6408e80bf0339014e02984e1820627f4434839b0f6a2722101c3c507820f0c43480c10ad60d244fa405380a601743da8169084227ec1018e09073627aa259ce09073a2672101c203123a28a44854203877e0f0c77c405380a6017475287b514b629644e6879d0736295445e8a44821f0e04328802680a715b42a6858502d2014c7a6847909c6043c1df86031c9a47cc0088005040612d473584b3021a14cc38486cb0807106c010420388f210f421689ed0a66034c711418583ba0ee40ed40538ada15342c283bf0b1e162c1e08053021e3d3427090f71da210f421d8097007e3d2c892907126c2175c2e68185224e448c40087510d3a5492087c3bf09c6043c1ff9248821f3b346fe82c680a715b42a6858502d2014c27182030806043a101c56d02d2153451884e325ce0efc27785a500e2476c1014a31877e044410144e3877e0f0473882c721ed043e1df84ef09da180c8f98011000a043c101ca311ff238d41634053877e0f0402990f709c23d32029c47f0ada15342c281690b1e162c1e0843d0876025c93c8a311e1e3f848068fff04064b9c27184e11fca3f5c0299010946301f448a80fb145528a61cd886893f727ec49a854714b528961e283c1148d1c363868162805b00b43124107870e271a081c107020637ac55b891d0f4229e49af865d0f5629b2206c3bf078218342064a098cee1c5c10c49778ada2822081c1031bd6291245ed157164625da3f2ca0d14fe29c4647470da4861312083c70d020e13ec45e41079c16041a386c1071bd6040c5228e550ada28345314107820e22f47838a250e1a0c5c03e87e51bd60e4c531811d27560ea46eb897a8fcb01f4090840f02821f944394a259bd6274245ecdeb14e51c366f58a24820f041c55a470b90de103a083c56f05ce277c536839310d1040e210870b0206041c2358a14833b06740704435a59247d42cb800507cd041e5d58a310207382c3da856f0e16108451481450aa2161470784790a6638640818683117a003c00b8e20820705142a8856f08f214cc3da82191eba) (q (ReplayFast.packedGroup 6 0x198c3c5445d8cae4d52206c55501721e121a1c701145905960b283431d4a4eac1c883a912e22c8c4fe434380a60d0c000853d0406298a1a1c34300a61e8c44c840d0002014c29e83c507820fdc2ba871711520204af28881112619dc293851f117a13143e38a79022e274424a93952a960cbc53a830887ef0004029853d078a0f041fb84c2881b1594029434380a615941a1858b081a0d243bc8165097e3a9438f893308ba280a206c74302ca1c2c1a1858b0ef21ec447c88c90f8e16440008a07099a2a743fa95a9081a1f54434459180a616448fb848f0ff2138c3e185e912151f1e4f78a628b170004029853d07860f1499244cda866298a1a1c70b02ca0004029853d078a0f041e18a111d4a2a542b0858b0e2e048442a84cd15762254ad487d510862a1c1a194e8891f014c2b083c50782123a2c5c05302ca28447528a950ac21c2c1e083c3010219dc8fb858b14d91c2e0b2870b0f8e0b9c2af800100a614f41e183c50ef22114454884690d329fc0a889b2908f000402987e58a7a15d211fc6ed0ee2187411f80208f8f00040b2870b0ef2014c29e89c91d4a275c4e885611336220c060889a8e171c2c4e489eb13be56a420689d301fe2682385c3c107861cbc17392bd0abe19dc3858abb14f238b44ce846591160314232470b8e5e4afc00083c5136216b450889bb2a9656a436c894b150d16b639782e70a4e125495f92bd0d0619fc16995470041125614f942282cb014c3d787a702c911769d583a9081a03fc4d68b2312d110365e580f7070e1bec290851f0cae192c78f85a706b21b5c3c9868305a50c662d3879681ff014c000815101fe1fac446831882cb10340b2845d146e24cc481445d8002052c3f24165a7560d441d48165280226042718a6082cb059455d442b8e621c9c010440d94e20002029c05300f6014c20689d908562a0424a8a8f000240ac4da440d80a61034554845d155e16b4505838108562a0400083c51362523c55889b4881b014c2158a81081a00041e28a768857014c22e8aaf08562aa44998aa32b52282ca00838b12a609cc1a886f906a61f842aa8bcb136a3ebc24a8a8f00020e5c16f89d90e5e4af45338e01131611ec37e8a4f0dc60c3c733447b8aaa1e243c283530cc619442d9890908f61bf2215c05308ba2abc2aa85ad14160e043c4925f0de226d4120805308ba2abc1c08789272a174431b8495151e00041df83c32b361e0c32582d3149e254c3418547013e242421589d910ea20dc79f45ad80a612545068a8e8b2711f4a054495892a15c402987970752262c02984e314cd12ce3cc93f106a216b4299862d0f151256029873f13b21cb4554873b08ba2abc00083bf078612cc54085430b261c2c47a8495136a0e1ca6d817d11e6254c3c3855906ea18dc527809f085648cc43f44958002150c1b882930dca0c5407f87c709291e3e149831517b51c2e029867f0481164e02984b31502014c2b8845d155e4924505873f13b21cb455487370e7600043d5879915460d4416985230f0e23d436c870504ba26d2259c7370e76014c22e8aaf0aaa12cc16987850172147633f85228967014c22e8aaf0ae221ac505872d09662aa222ec05314ce014c22e8a0b072e00042a48779078a0f0c2b58843141e1fd4445898b0b261474554459380a611743c7451d8752045c02993ab151e04944ec872f1465117600085490ef2014c1e283c1078614745548ea5151e15a442388430f861fd453391f713b24af433b845c8a3b00042a4877900a60f141e18593151e1c2c4ec8a670ace2114434851d0fce045c38b83c922a226d2385c0530ef200042a48593151e1c64385851c90d300042a487791449215600085490ef20f141e083c32401125600083bf078a03fc24a459380a6164a429c31d072e26ba232d1e708c9123e09291f724861332055c8f5122e3d1c1d485ff0d19029605280ab0039109e2e585c91c550c661df83c50a6e123a081d4a9027d0006429810300a600044388427155e2a3c029855d123e282c554831909671eac551431980a6157448f8a0b0ae20e341df83c528e2520448a93a510d2254c47d87b51502262c1b486d913b209942468319112221544a844278206214c0008871120a12cc560855d123e15c450b8427151214dc2b287af156a4d7c325865711ea1e4c539867702c5109e213885292371bf44cb84e314e512ce482810310a6000443887a9123615c42138abb274a12ca213c557123e2454213491b8f5a2414081800110e215c448d8a8b143a14dc92486770c4e29e248dc9050ae21eb40008853077e0f142ae88fb123e1b642138a03274a14dc2468971111245b444589fc922b4d7c47d864b0172243e3418f5c920b040c0008871153a2a64429838d0206298c1018539149651c43d48a9490e321c454c80530f3e2a3a438c8710aca1de429d899b0fea1e7c3da925913c921c60298aa90b27164c3c7c7a11415164e2b8877900a61e7455193a524921ed4533898b0cee27641cc80c30b2615ac55f459387820f0c2858465110e1ff492c400190a6040c02980010b261c7c3c78a8f1d4a282a3c7c7790a761e3c1e283c314c6158c992478f8a761de41e283c1078615c475287a314224e9446c89fd12e219dc2b180c51e36119238fca9d1d4a28722c9c593153a059438f8aba82cb15c40298aaf0782) (ReplayFast.packedGroup 6 0x20c44988c5b1bca0e7405f815f022e0474689823b197e03e4370832107c20ad45ee834b06fa54141319544847725045138263047524c6a6b87ed10f6026c2a4879d124a317428a82009257368c3ce8da48f8f24142c58549074615bc7a682e70e2e24ac61d8cf5073a02fc08e815f13461fd464f87d512c20a1c3e3492b8ade0b9c2a494d701361f9c3f6916d10f6248c28a856b1b82249631c84289247513c92c8c0e877f2efc1df8c9e92433704485c56b018227ca482c58b120a455c4858b4515ce222c3fb87c1019a0304233924d1e9a19dc38b892116ae1d6456a8267056d1d661be828b0cc253fc361830f0c161d643c08fb892433d342b780c105ce0b54586891d823a3dd2485c90b1671246e14594fe921749348ab867715ce117c5378b44920b162c5aa879d16ae15bc7a682e70e2e2c34595807d120a2b9c5a2856b286e242c13a8ad492170b9c1df8b0d078a2bf2482c2e7161a06745954903a2c20372464c2890d8522f613381e514bd226e13c816a91330e6c08e889781f65702448c733013209d43f687d31121050e8bf90510285224603e80e284f3162c0b4827888bf02fc0608c4684f3162c44891570b16224413c8467019a35042b58c1f073a02fc695807d1d1e218c13185a91746198442a81cd0d8509e6448858b22ae34dc2a288910d1e162c2a881450ef2307c05f8897019a3504445856b10fa105c3fa87f91746210c3e1828908e6488c22f8f930cee09e410c86bf0ade3e1c32785b10a6611649484897983e0e7405f8545103a34ac6a08ba300fa222c2b588630ff2264c13187c3012a488c33b857b0f3208641ad83a70e2e465466c83c5190122462c58551028a3554448879d1aae15bc1d493371e0e350488a8677025633642b580c10e2e1c9408e9259078a1fe464087d30f86118491184151a6e14cc44b90791eea13f491d8482912f34ac03e94cf04ea465c5d148919aaa307c3ce8d571e0e3364695819d84de01f40ce4883888a3502438c27f12fd21a61c98c0e90ab02bca424847a92e08f2422c3390eed0efe13e83be8f8f1ccca6b8bbe8e3f0ccc4fc470d866653fa2f4d3b71c6d162e2c581708b5309c49a7458b82da162c2d485e904811c2e2b58dbe8bd301ec65e8285274a38b42af8717078a0be468845a98b1609042c58c59019a0a342c58dbf111602fc6f1807b197a0dcc3bc816d06fe53fc18782f9073a344409593d90b51162e0b6858b0bd21c2c140870c8e17379c140837f2ae61ea46f445e98b1605b42f4870d04c60ee414387a30e161de462d8bdd1ec202fc1ce837703ca1fe4411823d0cee020495e82d5019a344c08e8aad1ee11c361bf95730e171e8c3cf8de48bd3317c6f387a91bd23bec5f08e011b89162e0b6837f0b1617a414294ff1c5a1c5c2b2837f2ae60be4199879f0c4f34541e28cc08bd30a141bf856529fe38b438b82f90666345c2c8c3c51985162e0b6858b051a1e7c2c8879f0ef20dfc7b080bf073a1624a7f80cd061e0be4199812b1a2a330408e83730b530a4c1148f6e8b23162462e458b82da0dfc62f80bf019a162c5f0828b2ae60be40958d17023a163e2838f768b173d843fc87d3017e099c293c0e100fa361a271cb9304ce303a266c6b726bd0f261e492a50b4913162ae878289874d7c16c86ab092b1cac10c42298fea1fdc3de883b045111162b58444891f0e2c45844659e0a096a222c67905750fde1c08998878b4b7c92c43c38012120a1e0c4fd1ca90efe19a8c3c840707a41d4868704fe38b48d591c90da618142798e5082cb0a2cab1416391e6240427540538ae211e42aa87850f161c0c1a88357122e4f6c3cc401b8bae0f8a000c899074600041e182030036059402985651236168c2d480ff122e2a2454c852713de552c4f285b3257d000644c83a300a61ea41e186770036000448b867f0d1229b41df89908003014c2b283c30cee000429e83c102c6298a1e0c053000214f45028349023e014c2b283c507821c321e1c01b1132059402983c307ee0e8c040891712121c5c22287a9152a123c4ef44459532123c4f243f7913202041e182032492147c9ca86370f061c5c2af801b0746245cacd83f700a600044a78a4b22f2298a1e1c20311320594029800107864924040851f0ae24ddc9ca88970c6e194422287a914b229cc53d895e888b014c0008a5514da45e44ac43c38a46080e02984c5000214f410143bf80a6158c1e083c308c903fe1c088a08037059400080530a7a0f141e1801b01fe13142b183bf15821de499243bf80a613142b180010a7a0f141e0879f09c615d44ce88a91c5a4e9444987170ae2130c54e40ff803616642cb88990002014c29e83810cae117445093950db205f428f80ff2492298433b862681ff014c44c80010a7a0efc1e283c107861234444888101fe49244d686770889006e2cc859711320594266838111421254544801b26aa149e0be80ff137d006e2cc84cd0b2e22641c088a102ca125454480010cca198c4af8a59013e03ec00d4495899a226400080530a7a0efc1e187a9092a149caa593550a3e18dc92484250cee21d4440858e8a4f1664266859711320e0445080530f522a1c0be80ff1375133602984cd0f3e1ea455d44cd82ca014c56087a31569131653c816500a61e7c5394495913205940298ab514aa1e7c55d83810ab2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2db41358ba2911f09c413a8d5490db2e8c13b8bdc90d321a460f827718b521a6135826f1aa9211e2cd8fde908b3d04945481f872a21a23e3cf61188d1f067b08c3a8f771c5c040475998ba2f7c2ce8da48b23164404e809b15a916465df80991671053e3d182408143162c050814f0a4e16446f387590b22379c233826304d6099c6ac8be106fa1984aa286c31a2e0e7405f8623023a37a46c3815f0636530a2c8c26304ee09d41378d5917c2317c1be8f4d174a551438b8dc50666345c2b585908a4f162c05085270f76455c6f347bb81421f046ac858b0f761eac6f447bb9b8a03042b587ba8f83162c29391570b1602840a78de70a9a49340b4867716b23714060856b0f7637a46c3856b018201f43e3860d10c61f343e787d10fae0cf444087d510da234c23084130d4a105428783cf0c6e51da3ddcf071b0e345c03e94ec8aa71e448d087b88a4f028462f80bf1b8a222c3fc87d30a4d053e050858b029e35642a9827704d6379c3acd15718bd154e050814f1ab2369c2c583970aa6317c2b793371b8a19dc060856b14d1154e050814f1ab2369c2c580bf072e154c1d38d17062e04742efc2b702be1c5c3fc916d0432208c42585958cee211a2a9c56f017e1e6433b8a6f1b890ade1cb8317023a057c3fc87f722da208c41d884b111d053e0508da70b160adc2a98b590136151c0a78c5f249a455c33b8de71b8a1a84060856b2541053e131839d017e099c5f0837d2a8a345c08e815f0fea1f540a7915101ea330c199818b09790ade0508da7056e162a2a9c1690b150ade92681690cee2d6404d8dc5028703041df833d290502860a1858b01420adc3d2915717ba37041388397256603046c187f90fa61f1a1f0d2b317910af6191831d19810ade05081430b160adc0f4836d0ade455c1d487a507c2445499b8f070bfa1c943448d831a26008403e83170c42199c15e8b5512e6374c30383df031e1772223d2b316890f0e0f4827b24790af60a28389015e56e41b182bd04450ade05081430b1615bc8ab87a5266e368c6e08677018215ac20b83971c3909e69598dc08143050c2c580a1078609e423382b7188e03342a942b784d60db42b787a1088e2f7c6e180bf03ca0adc4ae8677002a34521e1c0a10286162c1e182788aa7154c0608f070256247460743c38cc2119c1d588bb02d602bcadc844b2642232213cc1430b1609e43d28c5a84f30f84135839506da3c1c3d28dc11b0609e4689423b87864d82050c58b0286028411d400180021652001c001000512ee00087ba814312ec05085df0f4231746e1887d17bd12ee050875918762efc13581e509751d661cb8759188e2db4959939924a51d661b68446897702fc4ae8f0719e9028605084bb0aa5177e3d08da48aa71e8462e44bb872e09ac3d08dc3017e15ac431807d1b090ad619183171a2902861b68397014230ec1358f0719ea0ad4243c317263902861cb836d019a111c623845f082e4acc2b78f070fee387c0958c0f10761c5c3958725062e047452e84f31ee22fec3af80a0888f3c1c1358397056a1fe48b687d310960ebc18b8ce723a6340213cc31700fa0ebc9f292648477050c2c583e104f208ea1f0c7a50f42379213cc7a506da368c62d946f072a09ac3ea884d075e3c1c18b8d1284771e941b68c5b073a02fc1358f0712722c3a0a1c58b04f2226c0a1915704750f0624381288477162c482823b02860f041f0858b08ce15349268f4d11761a0c33f8505051a154c3f3916d056a1ce44a085b302fe0f7c36184470896548c29685df0975154e2a491510e66154c5c043e188ce198414586c306fa3d34a7f80cd0e2e072c10f809500f21f9c3f5916d0f82117c3ac88bc87830f842b782e7078224849f382b487c3119c14586612a01050e2c5890507c221140a18f4c8c4f0a04196954506a639620a1c6271b06370403e80c1103e360c5d2830f028603e41998cbe8c4f1c5c2a4879d1b8615ac060879117be0df45d2827d06665514313481f97ba207c3994845874215bc7a682e70e2e21146e089031b0521162b79255249a1bf47a6862105ce224430384fd1089224644891851ae257646bd856b0736225a448cefb112224865e48bd3172615ac44c49039a2615ac060807d078a53b465f826312c1207e04c890287c324142c583e1103d22f662e888b1b85207e7a6924d288a4ddc2a4845f103e1e7462d8dc11b060e742b5888b00fa1fd443187d504c645444a08cbe903f117c6f28c5d1b863614137839d0ad601f4431434b98ba0d2c68a47c780fa03821f0c56f05ce0f8403c87e70a2b45b415a43e185ce026477d8bdd16da2e4c0ce8bb0847724142c5823b22ae0f8461d851500f21f9c8b6888b1b2514562a48099177e0a2c1be94ff1b26222c3fa87d522a20ccc64f43e1a9ae1fb440d87e722da0de4926867708be0ad41df8c47117a0a34aa2837d17910efe2b589f282cb0df40b2434b873648e215ac45f124615ac6238d01073a486a11dc90506f215242c5823b12564934a6b809b0cee1fb443d89210c721e749ac8dc2847708ec48285490b160ad46d1856f1e9a0b9c38b8cf51b260e6c08e80c113461e441df42b5a9ae1fb443d87e722da026c1bc85490ade49341738677124218e449293590a2a4964680423b920a0de42c587c7249a19dc49583a329ae1f9c3f5916d103e) (ReplayFast.packedGroup 6 0x111e1d88333117d109614688ca858b16cc71640eb8142250c12e800b11f605a4212922d070203ac14283a10aba1e0c9ea9395028a551446d836303de028412e8381050a549c1628185850a38b434384af0d8229f48b88184884b028412e800b070203ac1d08f2487670044002811285ef169c10ac683010103ae050825d0016250c075816911f615743c193d5002648b410a42c58d66430210ac45f019a3e52009c3812a8a56a419c8623294a004a075c25d051a002e050825d02d203ac10a855d058a0e04aa282410016250c04a83a3125e157c1d9842501820bdca1987f922da1f0c45485750a1e118433b869b010232fc1f0c71707890ece212948307360bde68a87a91a250b1619988ca842b03ac2c4825c821f2f743d48bde81d7097414080a10016250c2ae9395042a18dc0b4824107660ee4131809508be037c3e687cf22da21dc3e393d10f8219441f080eb05ee1ea45298c5a81d715749ca88fb0ba256a430d85a7002714043ba400b84ba002c1d0815702d202842ae8381125e552c294831901d60a0422380a10aba0974aa588cb058a0c6407583bf245a4e542e883a1028a0e049e58711021e004caca8251294e119601d8113002201fa212cdc1057f1ea46e140eb8142157412e954b07424e542e88145070219bc344933101020afc075886505d30ba48dc43198aba0e840a2838103d22e94ac5801301d60c621dfc55d1179002e12e83a3077e002c12e816901421574212954a888f12c4237844885ef0bdc6f24425a45a033422f8fa687c34e54087933f0f29002e050855d028a09741c095a9291a4e5400595491c8e23ec32882130226001c00f81f306c6219419783050db90efe066845f04ba05a4050855d08da552c1df922d1f690efe47d86f70aba4e54a46814507023bec3be866f267e18bc04092bd08ed084e00b80eb04250c660a28f9f2b150af67a890c101aa3ed213cc28707950976050825d143609e215acf571e86122c786427982d602840b8825d25ba455c2d4845f019a0e344e3856f056a09e49af864b11f6051418c82bd06763e3435586b70f26230c1928a3b27950c66050817104ba455c22f80cd071a271c2b782b526be192c47d870702fa0fac34187930c0617dc050817102564b748ab85a90632141446143198d6e3dbc7c78f971f2210148c242b584f202840b8825d11f64b749a982d90c2e0ad413185a90d0a069401e8465056f1d7c30442b5856e028213cc0a102e209741c692dd1a6e2e8c04e8d4104f22af42d44279818215ac36283911161097618c80a102e2097415a8dc1072e09e48b6884b077e37941918e491c8e2f721dfd3531c8e32fc4298bdc863f0c7407c864686330c7c15a825d02e2028472383190a2a1eac13b8dc32b7e2f7a1a5c09929050c66723856f04ee4d4caa48f0712060e5c1a583e1075e0efca008faf06a2194418c43e1872e09dc1f08099290632ac1888d0087c32e041888b92877f212c426885122da1f543e983e1013238c406f80c11b690d2e1cb8ad5088e2bf4586916d2aa90c7e15a827701420e3412e8171157a391c3d582b705ef370c5ef8e0118b90ade1c68abd26a60ada15ac2b5163a355412e8171014215bc723886d174602646a094830ad603043dc83910f221f343cc850f12210ad6050838d1aaa09740b88abd1c8e307c17b8ba284bb05c405083bf04ba0ad46d18dc11bca105c1a58b55013651bc2a387ed0faa1f4c43d884d110a10a462d86370a9e15bc55e93370f0a0e1c1c5868b0d1232fc5ee80b9063e39246e9834517b50d2e1c6856f157a21a42ca8c5a856b0efc12e8425014205c415a83bf04ba0d2c55e8365070e0e2c2c882bd04ee0ebc1a387ab16ae207c5ef4591909a1f54a3785158f562d5a212c7ab1b490ad6050838d077e09dc12e81710ade2af43d582b484bb0efc050817126a614546d18dc1197e10945aa809b28de151c3f6887b26b218dc9018faf0db2374c12e8f071a2510966d18417277a4d7c6e986370a7e0e5c95987f510ee10941e88d828a2b02840b883bf110609dc783851519ea0e4c2c8451582e202841df88830a2a153c4648f0726a6240c4918f07120609dc3f483af109621348b687d528de111a491c277068e0e4c5868b93103f51bca2382088a2b3c1c13b9353103e240c3f48514910702840b8838d157a02840b883bf26a609dc15bc39708be15bc78387e9056e0d9c28ac3af0a2a212a15bc7e917f60adc63847e9862e0c7463845959bca0c8c1c689c71a2602fc15bc395023a0adc2ca815e8b234d4c64f8b3906d61fa407c831d0a860ebc6cd884d0df21f54985859102990d2e43483bf0f562d5c5428c5c856b0e5c1c689c718ba02fc68a834b056a0adc2cac7f922da1c5c411884b0b2a1e4a1dfc171014234dc4418d41018215bc55e933706ca0e3433b83bf1639220e60f8d55110634da291c6870a464e9428f8e2d0e561c9448282d32a8d248633b8908920b169caca40a981520072481c36b06ce2bf245ec8c907520e340a2948d117a23ec9af86eb0dee1df437e8b61257a236c15194b5128522f61c688fb2a921ca437588bc9193557446a9421117b1bf4395959485ef38046a0426185ee0982448c7250df9082604e863d0411223e33c92b090db223c43645a98b52224244dce890b4d0bde17b86d32415225e27986bc9123)) (q (ReplayFast.packedGroup 6 0x125a442c88511ad053e347814e81d7097c07540d183d203424f2c75b1e9d270e1d289c293c709f461e49df86720ccc33a49dd8bae3b4a4ecc3112bd120961b48824919f0b644674325871a0c924ebc7ad0f5e36ba3c3c51d070e27440be85210f0e195c16988f52815274e07c95c093a30e1c0be8788939f1eb43d78c66937326e461249c9813a099ca7c49bf8f4634e24ddc1ed122d26e63d48c22936b03ec63f49ad9a721ea469d498b9316308c13a8b64931709bc1338ba68dff534c37f8020842709dc135827116e106560ca80470086250a01cc039042526160898089128524460ec922903bd1c1e48881b48cab008c4c2952a884f17e427542b9935a1a32150c4270c49097e15c887104be38e415c827d03d20df42b9885702da48f40d8c655136502b61be827d03d202b442b83a124961c6c4c5860103620a844d6802084bf15cc2368e39057209f44c48707074207a41be923b06c62e94199837d04fa55141d095bd04bd1c1e1be827d131255140f483a1174a0ccc488924b0e3606f45e085710e0e056cab4499b8cfe26ca4cbcd210f3e347a383c7970e0e1e6215cc2b9132e38e42b9816d050e565c42a81ed031e26ca4cbce39057215cc2379389019a0a1c4cb8bc1015e05b24c9c99b13250ae671c82b9271126c605f80c1189926be2b192228573033415c499d8c3e0082497cff7026640ca15cc92f1c720df4aa2899d0bea50ac4978e390ae60ae41d1867f0c3e245a15cc98906fa1a341d1899703da0eec4d782b9136126764978e3906fa55144ce49b38746245a4cec573133a05b24d8c98906fa11b42b883a30f2e2f04ab48706933b24bc71c8573136626c44cbc37d07460eec4cb81c9135922062b28575126622a48b6888124b226745418c0a936738e42b9892f135e26c62b883a30f2e1a0c39b84f308d21b0a4d7c98906fa11b42b883a317820eec4cb815b066655c4a3049ad83da50b24d0c39f243d26762b28f6124b230224cdc79f0f5231a2459c8b30b81265ea22825e932731ac3d18c6693230f1466641ab8556576a049c1e9015a07a442b81a30dfa0a8404940cb84fa1c6c0d580ca8f8f09f40f4837d0f8d262e38d81a3012526260118df7130b18dca1f49818b9254da3cad33f0f2925fe7d080d51e75023e04793b892f73e8485880d71d8d0f1e0c583c7232925a623c897112d201fa4bcc8ed20fe1e324b8c03f007612d23cac7950d1925a6031806724e906b60d684ec8fd34b9c3f449658a42147c2c890af09d91fa63f485f903bd1fa60ef87e903ad257e0c781da92bb10f410f47c78bd61f1c10e4635817e18d24acd5a1004110ae3ba842b0eed254e3d18c4292a30dcc580494f80d601840ef494b8a3e14a42274809828e20224a2d013043d19ae316866a92733d049b8493586723752499c565137a3d82498cfed216604d4812442b8bb210aa497c2871c7124ae8008ed9026640fa2eac5210b22482427542218442175410d49258d9a54d2491d21f09612446ab883629207496460548a7914e488a46dcc270f3e3092464c66128e922fe14980f925a922f620b80c51c3d221644287ad0f5e1e9c6f84885910a1ea43d18d64910b35843cf8d629107335c66983d119a11cc6060873090e315c49d2486d85125402434c8f51e8d0b0e38482c290a311e4275807125c900362ac800c909b1bf4486481f89f211e42b8872d1c763d1c8c484ea8e6302fc60d43b189f21cc41d847e98b9e18923e3c043251d029e0a38a4c8127024c053801c8f83025c98a82228f2b07b4110475983d225e2383c7370e0e0a8ca3088f48e0f165c2cd85990546498a304c0bf018231122d4c6312afd138e30484e30b52337a36ed4450f311ade13b826b18cd182627186088d0b1e9c6d8464783160a248b446358182313a304c323063a31da301c3171a4516a61908c6c8b2b16546438d650dce353a2cad2b719121b7c63f45918a424c3a28ac6350041138e18d89888963199c32a80208127024c00e44af90e20332250c1e904f6086a224c4491c9e1132248c6df092111de9df8f1513ce43d222fc47d09dd111e2d185970e250ec623c86ed08560b0e1ef95d28127259404940a983d209ec05442138076250a107c47d0dad005e00b847f211106360038113128502a61c4818c8147028c05441858436087c2e48fd081d715cc009c16d001703ac13180a1001609742ae939511f61e0cacd8145070255140099527030a52d41618476830b097400580a10702004c1d080eb04c655142ae88fb0f0605144a193d50309004e050825d0702002c07582632a8a04ac009855d272a192c47d87832b3605a40a284e308be0e6c18d811d041e05a42ae81450702250c07a922d11b640bc1d8833304260d8c0f992b5000e024408984a10a66157ca9080d701b23bda009c00b014203ac131825d291a15749ca8169088e250c6fa8012888f002c05080eb04c6097447d855d0f0605a49ea80138702553c009418591b60d8c0f78184841f52d4107844711951096003800f00fe2f02075c0a104ba002c47d855d272a03ac1c084252a4e0b0c142959b0f0652d40a2954508ef111c0448184834b06940ed418584ba02841c095270aba4e5432588fb1c5a06142fb8026884b0974050800b2b3615743c180eb296a4e5447d8145041e0e041469545088e109222fc7591bc1) (q (ReplayFast.packedGroup 6 0x172c3c6462b9e0a17fc973825a8a4f05141c4875888bb1cb410c42c5870626b213ccc410f5230fa10ac1f32426032c15d89f50d0a0dfc10a88e90256553c08e88770ae611b406680bf1ee9085606581f30d0a484c4fa837f0576558c95e856504c619dc293811f042a553c43b4215873a395c287853b08b906369af86572902157428e838d028a0e9c31582c5031907ce0098e3881ff18740104013a426032c15d857300261ba44fe89d303e6047c3c7850d0a6e14744a9839b04f222946d08717042a03fa4a9c51d19e233cc06080ff248e1a0c3dd478f823e15943c788ad8736395a3c7ccf1137a54f20f9c78f03e51ba606592130ae60aec009837f12a6047c1d18f25115a0e6c72b850d0a761ba24a9c1e724251a163428990925336943d48da291d333e43d18cfc915b33f43cf8cfa90ef254c61f481991d245423e4c50d0f911ba613c8db28cdf0c6c69d45c58b8a1ba2315c51d13a210a62cb842882b30c9c3979563257a05643198a0083e715741c682c503e5157e2af8af701fa2cda2afc0f901f63272214c683121109e61cd87191149045608a87e684c30c741b383ae822b224c8c640cb822a484c40c8e390576002c29c855d1252157c2ba88ad09d222ac43b88a9112645b49af88fb0ba218dc08f8e570736456413087a9019619bc31580810e2e131c28c8429012a250c07a80d30279032e005855d1252157c2ba88a922da456405e811f1cae0e741d1935f11f617441c680cb04f2259a065c14501961d649258df30e41259ea9e8c4c84c302f41d1935f11f617441c6814507ae26ac1df80cb0cde18bc315933104c2020240cc115242638e429c82bb0aca259c3d1800b023e15d472b88a911560d1c19e839d073645b440c9159130a26841bf954f0412184a4d0c20913e126164c2953d1a1126168ac80bd019627ea4b3c2bb001615941bf85390aea22a48b6915912ce553c4d54967a2b2259c3cf953d1b9d246e5ad879f16b923a607c88e891cf0df448d41158ae605c42b9921306fe045428e855d11ce1a1c7168285004e240e2fb84690d81239e90994810ae60aec009853911ce1e3c48148e78a72240c0f9d35f0cae1474a40837f028a0e8c484868308a203fc16989a103e6001c4c2411593ce484c1bf9527028a080c2b982bb00260e8c79282851c5a1a1c2b08539057615d4454916d22b202f4473825b26b64ddc0df811493cf484c1bf85730576004c1d18f2513cd240e2b08575115245b448149e78ac214e42ba88a922da279a0c6c9090d06114445082d3243e48d40c681f2941f305c3cf8c14941b34243cf8d06847f1cbc95e832b0cfe1a0c11f8501275d282e658879f1965079e1bf845a81ef1bec07b832b0cae192c18281e6940f0ca4a6342c58a3a0b1432b878a940b0ca4996426d84da2b62501c27517512806a22868d0c0216924ffc32724b527f6262816c93cf49144f389fbaa7a313a481d2452a7a240a101c2030eb1279e922915901821e7c62649d7867a389a3c7c8fb0e0a4d7c0a2837b24562504317878f0d5624224e9d35f0aba552c2e882f705b126fe9168942935f1b94ace45e98bfa17a24d6c18b0941254607e95ca8e7732dcad48cca8577254439d82bb275a15c49d289d7135926464df8d3c8aab15549ef805292f311f4a11473b84be0aec2b9857107524eb443894d10f2e1a243458951110a0c9439d4951857621c42b9857107521e5c38b93ad0f6a22044c888e386f60ccc8dc486b8f8621aa453d2272ac522064f4816c90d703044d7483197a218e45e6478f8aba4d7c3be89d08e771ed439d85650a7215d239dc5650e761ea43c7473b8aca22a439d916d1642385c58848278aca272a3c7c8a9115645b43ea925912f11cee45488ab22da1f5492c8f631731158e08e839b13a5148e1499458857738e415d8ea50ae20e8c3da879724921cec2918c4118121ea43cf8c3f188619fc3c3886b064a2fd461c878f15c514d657587a915d9148e71c8571249219dc3da853911010aee71c82bb0a1e14d428585390a7615c4924891f0cee11767938d98857738e412f8ea50ae20e8c3da879724921cec33b82bb114e247c435855d12a211744fb88e313cd146e65287a91945117613381e5123e15742b8886b0cee3a944cd878708ba1b642918b35166e2cfc5848af70ac6030c1cc831b06de0a4c07e88270a364daa291d3c311c61fac6788c9b1062148a4a8c7b5171e2b3c5e28bbd0f521e3c4a88bc2914f229c13381e503ee36643cf8d96914f4fd45e342bb9c72229c15d49f9968e1ea45a448a7923e157490942bb9c7215c492486771d4a097c2ce88a705762f3a453c79f17a2158c06188a693ef2cf43d48b3e930f047418d898693eb27d46d987a91b6127d63d1879f1b5d27ce7b1809f2a2d27c64f88beb0f522fb24f8c7a30f3e2fa24c8c56513e227cc3d489911a4127ce66783c51a4527c62b287a30f3e347c1e28cca8577159415d49ef970e1e7c5c449ed97361e7c5cc49eb873e3c924f4c55d123d279e6ca87a91b2d25463c38b7a91af0de44a8423191ae08be1188f93045e3e1a4c5c30f028125e65878f63172d06b60d684ea88e30c8423848d7a18e428c1168fba8d0b1ebc34248bf809225e218cc3191285082613a8208810b0cdc04242138426262a291c371117d0efe29183be85ef168417b4497873e) (ReplayFast.packedGroup 6 0x14ee29d8278920f09e406086948f5f20e428782788dab1434548468186ce31422eac61f0f5d16469d583590baa0d4439688d913ea164437b878888571a0421543078daa0c1a3cfcb010f522c0a394cb5b1c022b6a183cccb0f3e33320d4c30706120d4c0d4872881ff05fc07f48db800a478207fc6bf0d8619fc07f48ad936a22ae07c80fd163521361d3851d0f322134484851f0cae1e12452d4d10d12245a450c39b072e337a447c9fb1a31210e1cd8a188923150424848398ad63c9a374c1550dd108fe783823e8fcb150ca70470ba5ba251a292c3570a491b6e2b2870a8853168421445d58e4e25e217bc59705ed0a8e0ac8bfc84ab03cc151416382c61e2a049c2550125127e21c849e8b8b147c2ea4017828e005a259c4b30f25106601985c485931b6c02b41ff85924aac0ff84188593421416490ce8f6f426488691f920691eb61c6935f0ca22282139d0e703fa42c2132c26504e51bfe02294648d3f15749af864b13a11a66a5189428d2b14349234691932e1ea43d18d2287db0dd4a8b951e821f0a94087857311c605c20dac57109de13ac0da811707da10543db45a5911e1f9229ec63926b108ae7768ea909823b420f9cdb901f62d1a0d7c691035e1a5434c9146835f453c34f9148821711e4085410f9c7206bc0ac810f0746258411583350ae605b40f9870102120b440e3853d0ee107ce08f85610a7a020433b839d1cae143c79381f28a7b0e7408f853c857f294475441af821e38e40ac839d057e047c25f81af0a7b1c5c1e4c8a50a1a395a0d7c941064e0a5c1bd85a5079206ba15fc10f02b212fc08f812b0ae6141c0668906835f06bc165410f821e1bfc71c858b0141043e075810f01971084065410f82b21bfc050810f045624a2087ce05001620e4087853d057e1eb46e042bf9c020afa41ccb5515aa38045a247af8cb21b0a3d6c565137a222a3d3c91b0f4628a237fce3902b2115437f474f84ce4ac237fc2bb0ae22534752825f073a15944f89389289e02fc0f28267270111561bd89b8835b1d3c0d64349a9a61cb444e88d90cfe1bfc010861d0edd07ce29d85371b7905660ac81f30f4e30041a48c030a763a945fd827917ed0d260ac87a7180207ccad48bf91d4a2fec5fb8475023e14dc2b285751cae22a4455834922da224c421845522b11e9e0f981590f3e1ea46018bff0b17566c00941f382b22fc43d787ad0f4e2ffc6008c03121e07ca13cc9cf2a79056671c8279136e15cc2c5853b0f4605b4752837b028a20e40ac83d69073316c08f88ac8b1708ac752857318be047c0b68ea518be0e8c4b0833506f605142c5839b182e05660ac922a8b17395c28688db114a1c0408487170ee2071c168423f8f6a08fa13cc83904f2004cacd856512ce31ac626853b018226f4009959b0ae6260c8ac8c150f6a162a4b3c5650026566c3cf89670aea25d43f28aee92eb566c46d8c4f06f64a5404a89750736116c60b497586f6520c386c2630e19259e009959b115245b44c18975182d09e64b380cb04f1259e4c9925f0ae6156448f816d0016047c51f87a918aa31344b38537139d28fe2b28c531356312c29b8161139f476454849b98666540a46dc53b0a6e315a41cc839139e26e2139cac504e62baa41cc1f30c92236c3d68838911f46fc9e3426984d2223a51dc5a32a591b563d487a3199d0a8e36a82a2946f026c04c8b7a94672c143d18b0094631b7c57d4a2b84de099c5c24115822a53a2167c333059d128e0908719098d06460c884a29453246c3d48b5e944b2f3c3cf8bd088ab115473649c99a322b3241cc7a718d509b63d28b5a84cb099413646fb8fa62722115c6fb11f6484a114c11d0452057c116822b10711b8e37191ac94270e5c5094a21873a4aba50ed33f0b2e46b250dc8470905286609291ef272d100e225921d07be100a50bc04907cd284603881289403176c9bd871281d303a493c49bb86b626ea479c5fd00411496292852b11e64fc24f9c0050219243e2ac865d0f0a1baca3883512a9214742d394fb004124361ba89f2909b53f448447058a3a10a4487413f81f204fc38288188f9311e40da47058f921f722c9c631089d11ee08e831b2bcd1036206847b0ca2198c37886fd12111036906847b081a1c0c3458908801b00343288663109a23d43798592801b1564a84920d001a1c14345890c920b4dcc95847e18d121a2c450470b8ad21c2a0f8c3a92a92241439483530fc21bf40f880208fc31bac3f049058b421a2c48245b38ca2198c2d9430d864623ba127c363049e0c324fec84b0a2e4d32479c8f30f2d06561c6855d26da06524f3c51d1c5a4e9428f8026921f147420680b90cae279c1694787921e1e1a4fdd1e7272d27d6278859112021e2a2aac4790aa9014e1c580530ca622824f3c5b324ad274e23a8a76892311d424849ad8bea0a824d0c7990f2e176c2fe94450e8213449ed48b1870e22c248ac56b12292646999944e928f39cc2dd86eb05a6185c325865726a60ce4146803d128e181473f8583126912de2a584b6930b196c36145b1874e04bc3cc85b10e721cf433f899d0d85254e33b8014922b19dc79348e98b6604ba43bd5c3244918ae31592c88f1f4f2440586c28f1b0b4c3c544958d061252374c9151bbd080e1be82028c7b266c9c4409f8a8e18f404f8f6321ae4d62342c38b0cca)))) (q (q (ReplayFast.packedGroup 6 0x146c29c893283f3009c0ac8f6122da22a43fc88230fea1f5405f839d0026053c2b281eb278e1d3c3cf867713d207e400541eb804e2e143d48b86829f004c01383071df6004c01383070aca07ac0a781590b4a24b4519414f8026009c1838ea5014207ac2b28f61017e28ac8b6814f115219dc0fcc0810e2e1a542ba41eb804e2e143d18b888027043c2c58013134e484a009c1f9242607ac009825f11ce12bc49441f9a4260dfc1d18f2503f10816254850083f3009c0fc80c1040a056471688710e2e0aec050420583f215cc1138267029e033433b9389051a25320fcc027141507ae01389ee835317ec18441a789f2082c3b9841b0761066e9b18b9e8253253c488411786221a02075d50b26e1037e0aa959b02e5009e71c80271df6009c752921300160e8c11e80df0256045cad483bf11f64d7c36c80eb06720f2c1318573025247dc09287f709d20c4caab902d01ea0bb2094c95119fe30341028b9081d7009c90983bf1d4a04ac005814b047a2c3c19c80ea822f009c909837f2a9e009c9098339022e3a9406f812b0252002a0a7cf61017e0e7448241298ae6053c0668635023e3dc41898b9b182e3804684411781be009c11e92131d4a002c0a58b0f06723a9409580eb819a26ac090883e81bf484c013823d054a037c1df819501d5037e2b980272426229c17385290a3e0dfc39792bd065e3a9400583a3047a0a943718129029e553c13185610ae6114410a80df0be2057206fc215012a02940d38309022e18d406f4129804e08f4909837f054a553c09441618182037a094d2bd0e5e0cbc3718573114e098c17385291d4a002c2b0837f074611444d58129140214043b94129842a15ccac28095014a069c184811701bf037c3e6916d02c1040e344860711361dca075d35f06fe3a941d195ad065e4af43978451289637b4a1581a903ba018c09440279c7207ac01383a3054a484c47d935f0cca066c075827d03d2149c18c8721239103ae0f59213019a009c12f819b025608f42b98e4708da052c07581031362287a0cdc0270792484a046c7f722da46ec45486d50945009e0468027242a07ac1c085650206066c90981f91a0e0f14413871707c236ea0fcc9e9001615941c081f9049e0f14413871707c22f5a0fcc1f9019633ea127c27506de23ec36c829323ee371c3fa8095105e250c07a92d483f3030447d86d912a209e4686850d0f5a491c34587ba8337040c2b2822707021dfc1d5823d0f62347c5ad8dcd11f20a4c4f480c12866033c00587f7024a13a48dc830f078a210c0a0871d0335040e11e87a9161e29040818b5513f2247c9c494330ab219dc3fc886b13ed0236013921503d608f4152808d049e18bc0ca89e9019a002c09581f91a0e31345e78293073647dc09280bf08b61fd20fcc1f90cf22dca0fcc0c106de09d47008c1505260e6c8fb81251b8e1fd47088f6b03f21ef2127c23d17d2319c68f8b5b1ec20e7414989e90fea373400595990a2209e2046c23d0f522c3c520808d020727a4005408d8a6a2d5456c891f0b3a15644fb4027804e1ed40f58381074608f41528103242623ec00586d9049e103404680c112a236ea127c8fb26be17441d185250702093a046c5730119040e01387b503d608f43d4921300160a7c065811f0642365420681031b710a7e11e81eb11f64d7c2e882a5074614941c0857301820234127cded1d061df404086f105d22d82046c8fb26be17443da8525081a19442d987110a06242414f921f049e023400f92991f6a0bb69808942804f1ed42b2921503d608f401382ed0c5e23ec9af85d100161a445b98bcf0cf319e43d7469187460dbc13a8691189a032c08f8f61017e0e740f28d971cae16cc28887d88d23380406080cb04f254f4620850f0ff219443e188af121118be4fc87290a690bb66e68be918ce2d6c0f2859d04ce23ec9af8daf03ee17443288920804f1ed42b280cd242a07ac11e87a91356009c0058b54804f1ea41d18525070208f415285730d2219dc92480810a3e1cf4aa59395004e16cc156862f08da0bb47da88cb1f4212ac3ab8f671f6e0aa40e380568d231e9c3488bcc8f4f1a446259159073a099c482469184f2143c230858f910e1ff4a9e4537a3ee341a1f0c7e10101040e29b89af01fa040a0f5c23d03d608542b289c10f4e56e407a95e30d220f2614382f883d708f42b283a313e2163c3d383c913260f84005811f05020be4348839b078a260c5208e570e2e1fe40f5850f01021f0c06088ae87c308f42b287b50ae20f8434843c98b1e1e9c7b080bf073a1fe4411874f0cee02049c487170016047c1e4458f8aca16920f5cdcd0f463742059c21d043e17740f58045087a02ca11ece390b1608f229dc8a7076e26621f0c3e10f2d116e7089598847b484c71c837f123608f4716887108b6549c18780a10e2e56ec4838a0c85771a5413c423d9c720dfc22d8947123638e41bf8145074614ec2b882bb0f2e156c38b85650b1e159471c83a30ae21e5c38b93890cee0a94a27823d0fee099c41d8a5d13d9163e1e28a0e847b1594a27839d017e1fe4411823d2562078c5128707082a20e229dc0cd12360284095858f141e2904635853b1899163e2b980bf023e163a4a6c0c304ce141c7ca49479c72246c473825f019a24a61458573002602bc42a81c90a0e529a48dc9a71c71) (q (ReplayFast.packedGroup 6 0xb9c56485692bca0e8c38b83c5158e2584079819d15990d860b58ad515a254f43fc87c30182177c9268677139108565628ad30bbe493410a867715a22b542b5888b06c21fe456787c313b514ae8ab85de86c3177c2b680bf044e39542338f4d0f6a137c066891d159108562ef8f4d0e2e455c562839d1e45054e10a8bd881e70a34087828101e601740a9852b050e098c92681690cee0d845778c4f0c6a15ac2a943b7868e1f120a9c0f3050e0a0402e8b7481e703cc14382810efe14ac926856f0cee1e745b982e71d4a2d8c0508b6b0c26223c5b340f38a561e74143828d0502098c0b480f30a96033431d877f249a0e8c88a856f143a511473c93db08f202842b7863b02a62b9457680c105ce2b7c16a81251ef1054e1bb863b013215240a983ed0fce0d1c8b6948323ee31341738c0a81e70a04295877f0f3a05a4926828d07464454a228287143a176c2b780cd01e62b94626873305ce3a943f38c0b0fe60282079d24d0c6618ec73c856f074603047dc8581076e4f6c1b180f309064eacae88aec8ebb165c6db452b85020a341438b7102d22bac02e8c6918961ccc29587e7182645b43da852faa7a0282295c281051a312c143816900ba31a45b88aeb0e661f9c8b6943286c32bbc04c8b7486af0e7405f890524890afe82090e5026a400a0a3c2bf205d01b65e1826f16d101a61408df707420d841408149028e515400e806b04b201b403480230c6e0d5c0a2852b0a5e542c7a0821d10ae05b4739886b065a0ce40e5875d09ea1cdc064475d804618dc42280a110f217f4965811f0eb921e6295879690d70d5c8f5484588ce1b0a3aece4308863902027d429009e0d841ab80230c6e50e236cc19503b51b569d08a5c8a7f162c189852889471ed412e449384de256a11ec49306460c8411e44938daa0c7403d865a891b17342e986c288b70e1c3c486d90f1618dc22d805d1a8a35846a68d391aaa11d42b3848d1126128c4e38cdc891b14fc43a8889276a1f9407a8b1f128602549ac445b870e1e2436c878b0ada017431b846b279235146a68d391a5e14fc1e892f91cd221e4446848d2a1a124c2398b1f01ea14cc559875c836b116c0da816a8cf302fc1ce93c328761d3a22dc679036a017466688d7249a19dc7a68b01195e03044858ca308b62ffc34488450fea1fe43ea87c3192a1ccc68c8b85197e0df442b89b2908b15ac92c953d18ea1cfc65f401380262d320c9c0130325210e0098948907f004c9ec482f80263f32413c01316dd1f860098c648fb3004c6f747bd802636b23ddc0131b551ece00987b28f63004c60847af802631ca3d6c01319ed1ea60098ce88f4f004c66d47a38026346a3cfc0131a391e560098d9c8e77004c6a5472f80263762394c0131b011c860098d528e3b004c6f146f18026357a371c0131a591b560098d5c8d2b004c5c1469180263282345c01319691a060098c828cf3004c662465b8026331a31cc013199118be0098b948c0f004c5f345fb80262f8a2f8c01317c9177e0098ad68b87004c59645b380262cea2d2c01315fd16760098dca8b17004c68145758026350a2b9c01315d115960098c588ac3004c62445598026308229cc01318c514d60098da88a53004c65645258026372228fc0131b15146e0098d728a1b004c6b444f98026362226cc013192512be0098c2e88db004c5d9445b8026331492681b500ba33345808caf1e9a17f4113888b0fea1f543998079170a02541be8451850e1e52206c37512ad0fce1988774836b004c6628169190a06d41c68abd138e2ffc63a83e1862e04741cb826b017e177a0dac013198a05a464283e119963c1c63a8317023a33341b68397036a32fc9d68bff04d602fc8b741b5802606d465b8cc502d232141f08ccb1e0e31d418b8ccd06da0e5c0a78f2317fe0fa638b82d2836b004c6628169190a0f846658f0718ea0c5c666836d0aa213f40da8cbf1426053c1388bff170a149c15d838904aa4f7c78841b5802633142a884fd028a4eb4396847917fe02fc0da8cae87c3004c6628169190a1e8466643b1a7362212068c27b01a2170cab7834f07120df40b5436f8cb6561a068c36f074a0e240f48145243e09ecab780d10dfa4a2c0c78f110b92398a1b7c84501a109b61b787a104d90dbe5af87ab16b90d3e0f49583233d0cbe190813e863313b41f984ee860f3c8c466874918c10bb62e483e885770aec16942e98a9e2352169c3a922290aee448939a853f0d4426c427980ce473a120c24114063582134ced9291644ba0dbc013036d097ea4a8916849f1d448a6424184ee09c45f441f98aba051447d935f27962acc0fc407b802601ea11ec01300f6320a10acd9f0c7618e45de41f98d9a0b4a0f5c289112d05661b9877905260d3c9cb414f84d60e5498e9244821f004c12040cb8706062c73784b129e5023608f825c804f07a413e837d0bd654ac49140139c72043c0098efb0119004e0a7808d0702553c0a7921311f61b6401381591ec21fe44118013145602fc1ce808d2b521d0c752800b14a602544a180f52b961cec5bf8269195102360a78013004e023472380cb0a350236009802703f2053c1c085650ae607ac90989e911f6002c08f91b9065a0a04095808d0f5209d46588161204a02544df408d8aca332c6578c75011a54f20fcc14f0026009c0ac81f91c8e) (ReplayFast.packedGroup 6 0xc7c5c682e9180e07ac23388e70516198467280cd0d86222c0ea87f514d62f02174c2e90f510c7e2a487a90cf2301c174d15703d71e74675409f813e33bc0f587a119d907ae04f8cef063e0ba46718ce50f52455c60384950ade105c43e88bd10722e3439286770c4607aa18fc7a9013e33bc1d587a51a16455c45d8467180e033427d80bf025646147ba42e98f4a33aa04fc3970f520c7c676935318de0d9c04f851d121e12546728ce3119e51ec583409f85d22e3418f8ced19d6192460381f1077e338c583809f19c9192667582e9171a380467242e98f520c7c6768e4705d25574671856f05761cac60388bd19c90c7e3d4854f07561eac6758955171a0da4138831f160e23843748a1319cd0c7e3d4854f0f5633ac4aa8b8d22ae301c0f2827122f61d0c18f8ce31cce24349d493a2863f1ea42a787ab19d625545c6809904e2455c8bd8649063e31ba499c3e723960f92496c14b127a45fc64c41ad8ae201bc0d680f1024d22068ba85d7018e12b420d83e68ae74b648fc4565925a059e3a182a50ae622043d883a30ac218e42b58167078a52fc2b245738f6a15942b080f32a7a1fd43ea953305f215ca496c7a10ab124a6347810e92470dec4ff491b9c060d0a481c7b51a4517c60da891b1be21b9c6ed43159102099c3178695062a17c2440c7b10a720c5415147bb853e095a3cfc41f09a91c6604883628df7003c2ae935f02aa192ca51841f1286177c2994699871a50040aa83b30d3114960eb803900fd0206087817101021494142959b07021a1c716890313cd18e605f80c10ac114961c0828d0df618e4ab985248df7220441f4639ab3618e43d687b1073a02fc2c5816d02be52043fc86fb0c5d18e614680cd0e32158405f86388e330a34060863980f605b4a4089e9001604ac5208f6f0546099c34a4525ab361e8c29c87bb0736047405f852502da057ca4087f90df617c2040c79f073601ec31c83a30b3a15aca1980c1078a1fe438b88231c5a02043cb87e10cee15c43a7871d0c0e1c644d287d8922f0ce448b816c90830e6c42081e32a7d24861488bda849b0d7c126491f823a047c67a491d96be1b945a9491b8dc21b946ee491786fe46e2484c1f51136026459248f991f2386a483c5ed25f522b63b781d10ee5066e44d819b01322c5a455c8ad11562bca482c0f901fa2d4247cc5af009245ca319c1b501f218ca46bc3330595235613782771839233630c899c919740e487081371da122be86d90df080e3b1a454cff7026a40ca0c1c8e1030503be27b840101de49d2410c3891041136626c84f90dc2147a345c0fb0d15226e04d809d0339225e33189949127430489781d31db10ca61948efc912311145a4488f8f4a36ca446c12b230a051a444cd75018a30c2074c4a901d11a162a78684910b0e7460e48798bae25aa435c4451a4d205e19f879d1a751f1673a8f8104311c5606291b114411c361908c608a6b28e48c6433f8a6a08cc69c8169167a3d3438b805d1b620cfc0da95330fce20dc52e8cf90f6a3c1c6d18daf0ad2047c197433f846634e419f88e3187d0cfe29a82331a7205a459e805d1b6215242b792490cee19e45e1833f1df636ba19fc70d017e14d41198d391e9a1c5c2b792490cee0cfc4728cf88e1b08cc69c86dd86f61c3219fc535046634e40b48b3d00ba36c42a4856f249219dc33c8bc3050e2502119c5350dba368c1198c3f072a1c546d783232a32053c3fb833f06d20db441d8a93178636c40bc8cf88e2b08cc61f85351e0e1c52119c6dd1b462adc59e81450a6a0ea45178db106da1e841698daf0e2e3c1c67c831725e641ac5098291036a09c48c082328dbb2adc59e85350f8a30fc9d683a91b5e28bc36e47c58a6a1ed438ac3e119f10c7e1b5831e8dbb1e846d841ed8ade0d6c0f481ed0dba4452376d2c922d617fc10c4633836a03f45a7413f827e142c40c45fb8e2e3d322efc47908fe044a2a9c229022d14ae2a78ca688c730c41358d2e87970cdc3ba43618f4a1eac6c8435d902e51aa132cbdd06ba09945cb435d9e0e17ea132c5690bf647dc09287f90fee1f0c8dd8bb5179a0fbc060846314122a82119c5fb046605a45d3423397ba0e5c3e587f90f8617ec7838b9707c22dc49cd8bcd0cee030468c8bb4842b06741b8821509f613f45ee8bd5023e27542a195e70dce56c44c6831d17d60e445d380f3079508560ce821517aa08cc5ee902b04c908ce0a887e706e208cc08e82659e0e2e5a119d16d1e0e4eb45cb8b7105260c4c92c851704650856152821517ba11e42b6854b0e5a11749d58e3b080217fc1ae871527b61bb210ac19d01f215a478395e3172d06762ef82651596085456c819d15b601743ce8adc833b099456582151d4a067456a42658bbe15bc1328ad306c22b643d587a515b62b7427e85531f5e500437c8aab15aa23049a085ae84cb14ac56d836115b2177c2b782e70aa62b2456a93ad158a099408b8ac726a61e9456e4117823a045c4fe89d88a570e5c2958ad50f422b7431987ab15b118ce3da8ac90f0e2b1c56886138ad6272a295c5df1e4624ec38b812f15910d860b5821586c2177c2b682150a9613dc566896915a214ac03e80c1019a3a4210ac52b0429154e56c85df0ade0b9c564839b0ad254648b6884b0f4a2b749a98ac7078a098438b82d304c9067656c85df0ade))) (q (ReplayFast.packedGroup 6 0x119c330886c82f305e43a2824e82f3452c3a59152820f1dcc4928774818b05e40f580c51ad6041c27c4179818a13e40b481791a61041e0bc8d31249a017433b8d9106f2242c6bb40c59aee13e42b783f71a620e5ca35916d1096041c6c887790f4a36348ab8c3302d609ac062826107d9041e6bb83f71a6251ac8b6884b072e13e47238bb710a6392464b810703050fde27c805d1aee0fdca19953d013e1ed405043f789f205a40f5805d1b223d3438b83f7192e0e8c3fa87d50e6601e45db809508a2278c13e94cd0bd5114627c816903d601746c887f50faa01e404a8733176e3d3438b83f7192e0dec92685fd08a211546c644518d1e114221bc0bf073a49140af80a1023a18ea1fbd5330fce45b441b8a5d013e1ed46c2953d1aed0fce4358c1887db05e464b8bb7119236321c9c3e326c21bfc72a43058a42420216cc89b15ed03de2a792030f161bac1aa8514807b1dfc2d680810a9e03dc01e88c10f1100f63bf85ad010203dc01e875f0431065644d8b3701322ef201ec77f0b5a020496e9353032a0c149af88fb05b213343598583007a1dd2182c3f702d500f6302803c832b03dc3bf85ad010239fc385816b0efe16b4261808082e702fc0608c2a81ef1dfc21b808101ee185c35782d9072503de21b83ed0efe10dc04086ab2b5a197c18280f702e615741c681950d320b64a1786010a490c163bf84370102120432b864b060a0fca240c43707db4d7c1f687350d85004e009868b0b49118e198812a886f118c3558657086e4b7424091af0dd62a7c38593530db205aa240c481071a0e040b5448188c6197496e93532b3e1c2c0b5869926fa571a231ce7326be05aa21bc6170d4e0b6447f43ed8d524d7c3bf83ed11fe02021f6c6a926be1ac4ad6816a87d324249fd4393ab5a05ca119d35f26aa480c0b94199846607aa093c68f06d60e4c49483970f4a1a3c0cc81eb2306049a1c9c92907260eac783809f07c205ac783809f26a64ef41df8c2d17e6184c61543938d1e0dae0bc87a10f56043c6c7836b03d628bc1d483a707da30c21b5c1790f560e5c1b58233a8f635d20bcc3971ad605e40f5836b28f635da0bcc2331ad613e41d58179186615bc00a87b50cee09746bb8569023e105c38a41799ad613e41cb856f22ae0b4c99b8d8d1aee1cf4344836104ee520c1928179113508ce1198c3309f20e4c6c68361075228ba1c9c2331866455c27c4233813e0f8427c41ad96ce4b7461a41279ada51ec6bc40ff917612542b793a51e0e027c2a882d920f201c407f83e1186901c69d2872d11b20d241c986ad0cfe1ac40d692d10ede005c933812703b601c49d8818f12b103fe1b6855120f212542b793a51e0e027c18b800b04661aa410c872509e603fc1388a1287271cb446c84f109de1ab433f86b125ce185423e876f004217640ed423386da22ec2b793a51e0e027c18b8393001608cc0a78c2884670db450987cb0ad2098c3fc86230f861af433b826b150630aa07fc14f16cd02962c1877f033215bc9d284fb00163c1c095918506da027c18b839314261f2c47782630fee03d4311950109d220ec0a08077205a1d9419b879706a2571c6fa83e903b501d603a87a500ea1a3c783809f014a13ec005812109fa0c5c1d5812b07860efc4c78e4704ee0a3c81040759e0e027c05284fb0016048427e8317025601d41e18a2f077e263c0aa88fd11123dc203ac36d014a13ec03a800a814b22ec18f40759e0e027c08e83170aa205141c983ab0ade12fc50987cb0256098c3fb84e9107608cc231849508ce188c96480cd01fe540447781410e4a03d403b879706a2571c21b85330d9a12043b880a5066e01d41f4c19705c60a4c1358bf28467098c8ab82bb233602bc0f483890441066618f84fb001613f41e187790f4a08cc6be81991ae90f0e783809f072635fc1f08f2307d230d218fc55120f211ac076851d1e0e027c18b831f275a0aec00584df0786120a26fc3170cce120e8c9919b14250c7e61a87a5186103b62a89079028a3c1c2b7935311f64ef49af86eb08d610bc21f8533128603b41d98483024e16420f5c1eb1666170c173c05d02d507ae3d48af509be2cac18f8b150b8615bc9268f4d0cee1c5c2b4811f03d60f148ac809f0fee0b9c2748b310f3a0c84597814122ae192403b80cd0b060a34196897a8f53137c595831f162a170c9268f4d07461c5c2b4811f03d645643fb91bb231a2ca43d48b3105aa13f43958f768f530c7c58a879d08aa2cba395d05d12c1137e2e1872b09f62cc427b8b290dbe0c7c58a877f0f3a2cbc7a687b522ae137c04f8ae1019a047418d80bf1ee2277c7bd472b8b860c7c58a8ea51662493433b86490f3a2cba324c5c322ae22ec5708b2505d22c9a31dc7b5013d0f363da83ec863f0f3418f85c322ae2b8428ecf0707db0f8404f43cd8f4a2cba18fc7a11661031644587fb018a20941e68953013d07ae0608b26813f027c66887a903d6017467741eb813e33443d481eb02d22c1a174c417107107ae04f8cd10f5215241748c0703d62e3480d867883d7027c66881eb1df633b2174c09f19a207ac67682e92ace2e32174c2e919d6152439980990c7609d43f383ed22da0d1c9598ce485d3455c3d441eb86f21ea40f58ce31c4e1f9c8b6879d19d60ba48ab8c0685d3222c67241eb813e33443d4924d0cee) (q (ReplayFast.packedGroup 6 0x7aa044c075024200940f5812722a2142c03a85fb0789010e03a805d008602c401281eb024e022472f83a30e6625841438bae816300940f58127011245fc07a837b00ea02c404f8297064e49cc7a640b18736031401281eb024e02248bf80f506f601d472f811d06363d3438b80b124b21fdc41d82e505220ccc93940b18ad635ba044c12700ea00940f58d7f29d203ec7188341067a2ee4044809f1e9a1c5c7918d871d4a03144c3856b1af102262708c351282098c1458d8f2a0e35e2021c37b00ea032c14b83271282010c38084fd0eee071c166404382e6032c92f8941024e00940f580430112248a021c0c50196497c0b98941024e00940f580430206022607a840d033d010e02182110162052404484968207032c51686f506f60c9c14b820702e6497c4a08075035a040c6b641ad824e00940f58f63033f0a1c5dc417381962504193829706f6049c01281eb22fe01e448d80f5018a28b449182070dea05cc0c583e882e700940f5812700f2025403a81038ade3d3492682fd0dfa1cf40e3905d0806160c0b98fca819700940f58127033e03d48bf809f00ea497c08e83a3249a032c3fb94d909d235b40d6812b1b0e2a34062833509fa1cac08186351eed06b692f8f4d249a17f42b7854b1d4a13dc23c873711760b0c0108d8f235235e417e86fd27b6030473c80cd0d3a38920cfc09f00ea152c2b78f4d249a06b4062822322e608dc27b84790e6e25a438484b511ea032446e819f019a4f6c18d8df707723cf46fc80d31f95088e7a6837b25ea1bd414d82ce835b152c3808335068613f4a89877705a20734446412780ea0174093412984de394a093c7e722da032c09480c50f3a088c03a8437035a049c615422380ea1ed404f92590ad635d421b91571855032e6bc856b24b254f4065809e835b1f9c8b6852e82f34b1c0bc412980ea1f9c8b68129035907c6143818b2ba906b675280a0825347dc090cf07013d03fe01281eb1b0e047c23840cb8f6a361a048c091083d029604d955080eb05b4012c02502d2043c012828d06fe01d4aa2809e80eb029425780bf073a01d409080c4814b210c03a80c5014a027c52088710e5102960f3802480eb032c012807510860dfc05294710a3e0dcc3bc828d122e03fc25740a5821e01d60b4802580ea1b8c2b780250f3201d401286e3222a1c5c0658145025202940d68b9c814b01d437191571a5e349c2b580a51a6609d43ce80c5275a3c1c005809f07360f146e38f2318f6025494a8d28835b0e243ac86d3029f215c37e412980ea349c060856b004a1b8c88a85fd0cee02942b780cb0ab6051460c839d086e1fe441187c30e9e2e741c480af2b7204a42338461267e07b420a844f04460f5404b41298cee15bc2c2844908365114330844b0952012499087c1049e078c48940cb825201d40a78d250196306469384170ade009448a87988197053c09480750196455c697414f82d204a603a86e3025212bc1bf810f0a1a05140a781ad040611b20d6c07b00ea1b8c1d08f250c7e02742a2877f09b239ec478887b26b2146a0a7c0750dc604a4079837f035904a603a86e3021e0a3403a86e306fe043c286812908da053c0d6d5450101053e43e851a825301d437180bf10860e741bf84c50a3e1de41b980ff018a048404f80752a8a1b8a090c84300ea0474520815f0e521fdc2b8802510761b5207fc0bf10860e7403a86e32ac6027c149811d0626057c11487f710760b8c0cb83390c4604a47c640cb819624a2052c0750149032e03a81691a4a0fcc03a81691a4a4e6c33b8d27018215ac91188870ffa4964a9e80fe814b0094517407580ea4e4405287ab018a1e941d580cb09fa13ec1e1825c819702943d580c50d1e4e4418f867c80eb02943d580c50d1e4e4403a80ed05cd01d69c880a50f560314783809f0d1e0eac27d898f04ba0c5c0908075025611ac8164075a72202943d580c51e0e027c9a9898f062e13f406582770d1e0eac7238075051e044449e8fe8814b032c05280c5035a19f40a78c3102aa07c20a7c3ab272202940628323079a053c12e41ad814a03141d59391156e07ac19180cb072e0b7c130825d0f4254648b6884b1c9206b40a7d5190ff2208c9c8856f072e09ac05f83e1029e027c1a094930029098613080c485bf02941b5833e84c3032c9c886e9079a07c207fc4a3013d029633e9391019603fc618803d00ea029461a40ff8a3a4e42052d391014a03fa0f8c7a1186906662b785b0824f455c6ba40cb824e4e448ab80cb03ea466c1cb8369075607c412e8199013e121c8fb4199a7223c1c0cc41f1824e4eb40ccc7a10189049e0cc812707524e4433e8a2f00ea0d820ccd39122ae0ea41d58d8f145e05aa093c3a92722455c1cb80cb06d207c4093833f1b1e28bc0cc4127824e07c49c89157019607d48cd83a9072e35b451783e92906359a0f8d39122ae07c42a287a5067d07c69c8915701961e9419f809d0c7e0d746ba40cb83e24e441d5856f22ae0ea424787990f2e19dc38b82611b1e35d43d080c128d615ac06287f9275a3c1c39287c304ba027c911906b067e032c0da426187524e442b7879703e2123c1d582770f4a0d8413093ad1e0e1c9412e809f05be032c64c41f1872e4e448ab8bb523362eb43d587a5290603145dc81f1077e0fa2130c1271ad9093e33088448307) (ReplayFast.packedGroup 6 0x621fdc23d20c20fce26e905b05ce089482c43f1847a418483e905b05ce416401f83f307e10fde3c2844287e708f4830907d20b60b9c82c92e120ca179c02b82b320ae0fcc7588811113e0fdc833876525d90fde3a3931087e708f4830907d20b60b9c82c803f00ae0acc82b8e4505ae0b84833876526b6141c2b78e1487df405400c82e126950ace11e90610566416417383ef20b50ace1129015061e08f4159806503b10fc6933901487df019c15983ed90b64052159c13526fa3f7211ec0570b0608f4311810e847b05f475681d520ae08f40be8ead00ae0fb47ee803b038211bc91286ad056618e47bf43ed847a015c2838135202a24dc23786ad0b550fae0ab94b2875700149b0434182663f720fbc3ab0f421eac19f81f70f7a020403d94810f6a1c1434885b304ba274c3ca41f78f560cfc96e87a10f560cfc8ab8c4304d615bc1d5832307c233f43da801504ba19dc6cc8a13068207da1f4c11d19b90f0600f950b07810f4e36f951a81b702fc06d8ea30f9a142c4be43d18eee1dd41b786c0879b03fc25380ca86d30da450943c38d564a721dfc1731f650ebe8f280c7096d0dbe36588f2818f17f4063436d8f6a2e621b5c6630bb21e121b3c5e90f310d8601f893286bb02fc060860915ca2fdc8158c0a86af455c62743498136030406e87cd0f9e45b43ea834393ae4aca19ac03f07ca152c2f9432b85ce4422012c41100490c9e2098024864b102c012431f87a60092176c40900490bae203802485cf101401242e587e20092171c60d004905862b58160812709ec049420d841a448a081c29702050666144819885bf179c2b942d984ce0d5a0acc39b02b107c619981f0859f0dec46b42cd8a8a14f2165c0710dd9016602c890685631a9c17642ad85120dba126c5cd236d08a6295807a838f22c403d40ed873208a2049c3a90125022683e9591042102162e68a16802300444f9407d84ba017405040718e5a3a94042808909f611749d693ab06b6071c03888bb103e176c9bd802501da1c4c3b9876f115a50ac0ea923d0426093403e8ec2849b033431a807d1d1901c612680890ae213ec0e385510b0a3c1c44e8070849b02242b884fb038e1544ae741c79d4a05aa042c08500f5045e12690e2810b15c43968f0709f6021408b85c50b09045e39684fb010a0d2422e93ab06a20d649d6857109f611ac2a6937b29a60cdc1e5861b0ee650ac010870120fe18c422780a7298a4d0a042d3ab06a20d6427d8349275a1174752872d022e0cdc1e582cb285602140e68213250d045e19b83cb038e0b2a03ac10f1ac20ab408b8df105622d6c2a48d610ef201d40da810f06da0c5c08e839b07520b4c6e687170ad649643fa87f722da1f5441d884b28da0b941d780950522098c120952b23010ac66b081171be2043c1b68317023a0e6c1588c6705a6373438b856b24b21fdc8b6883b10960b941d782910a4e0902158c3e1021d01d603a82cd18cd045e08b83870562358208bcd61036a0b3463386b7022d0b3608782d30e2e356c6e642b1821e2af4156c3e118cd0a8607c811d0542142caf142a186422062073c1b501ce2e9a14dc78b12321e12145c25d272a028212cc72708bd069e2e685f92b2247ec977856d000a4d840d3888112ed083682484c1229907e604b821e82fb01f401241479a32009209bc259026e051a048ca3705b100e62a78e290af20e3447d8767051600e42fc86250d3e07e42fc95c7076647ca01cd35f11f61d9c0be828b0a0a153c7148579012200e403f8f5d26be189432f869f0df505f635389ac81230a2c47d87670a0a024435a8f5d054102462c1828b07d60094048807d115e3afc1d6820d051623ec3b3935f071a05a42a78e290af205f438882ad03de1b340fc841f11d6571a0bec7670a9e1bcc22d864b0ce5024614588fb0ece14149af838d02d215e42a7829b0562192c30c817d119a0c9419d847d0d9e1b3427a82eb01220d8a158c77d05410a6e96e82a10bea3d72145c8fb26be0e342bc84ab09362accae34269807e07aa130c323028109667038146849b577c76c4223915e0092108c2690049083634d8edf220e101c88e420b823e355209bc135026e3a720f7c1b506420c746b041eb91da21e41f341ad87fa025c216820a833f174c8db417387de00920b3c3a504b2096c0f783fb049905460b387e0829b099c9b74149ab4605fa093d15101f253ba090c7a30626196a081c32b2a5103fe9f0802481df12349b040cb88ee0092062d453004902c61e88024813f132c28984c881133a940b8407585260e5c18e83670aa5009e0f3816c804b009c012816a804f01d402e8026808703e438640278086049c03a802503d6022406280b106e254cc8a8815101f20c8428885471afe05346b68095081a2ee41be80cb186a0e8413e81e90bd637dc10d8181041a0a44158882d106621043f1809f01fe009c2b691f101dd032e093802503d602c4a9991510a8e35b40a88d7f0a16143c04480c5064203e403a839d017e513c63087f91b0e1f0c27b856d1caa363caa18d788163010c01281eb024e01d449680b109ee3244646856900ea0304a9e87f90f863d3492687170cee491c28c84608163010c01281eb024e3264a6b8c8b0112031403a88bb0f3a3252044c043024e00940f58089193201e405880431df62de2058c0250132))))) (q (q (q (ReplayFast.packedGroup 6 0x17043ff8803019e47140e1826b0f6501060df880f213100d630f810f020200d417580010b9e41c42e481d5095e190440188c703fa172c08c9126806b075401a8ed101ca160c072861f08dd00d607281bf03aa187c01a805f1d760404237403590b21ffc01a80e5000207542e785c90c3e18842cc85b502de062401b8641030e4b8c1ee8ee7054a3a2c24283b3022223ac02080590a0a14242a8801d0aee029a0c4c1d5101e3aca02fc61f0b9617242e781d50002062402f80cf03864b5c113937b1d6a00040ea85c90c3e4dec77781fd0c82200c463811982de1a8408c418980be13ac77880370892170201ac001037e07542e785c90b96187c1a28035031213ac76b8ebd1de2170493e84498ffe033c0e192d7044e4dec77a43459d323a5c74a8e9f00be00dc2e087ff019e070c96b822726f63a820c4c3450916039400081d50b9e172430f8eaf1daa0abc0fe92eb03110d162458035000206fc0ea85cf0c3e16d40b783dd10b2217c06787bf08ae3aac02f81c325ae089c9bd8eb482df108430f846b01c904062c180e5800206fc0ea85cf0b9a172430f805709560d14224816f03aa173443380e5125e3b2a072c44910ce05f4224816f0b9e07542e684ab00ae00042e485cb1dba3b8474d8ea70b8207f4157848b01ca20140c487db02a6475408044498b9e07542e684ab00ae00040df81d10b923b64211909f226217043ff80cf27e644cc82a931a8847440476c82eb222d0fae27c910482df06fc0b781d50b9217342e784ab00ae000430f834582fa3b7445983448707425c175909a868b3b2c7678eb9068a070c113937a82df188425288670b9a172430f859702de112cac891f31cea043c4bb83ea82df05bc0e8898882df16642cb8422800307440ea85cd0c42000485c8e5b21823afc2888867204604cc7f584a509ea17340e881d50002430485c85cb1d7e1444433902302663fac2e485970896055cac891f3002252cc19985af02dd00060e8838303aa1734102928300010e0e2c184f2840b112485f40018b9e074410281bf03aa17342e485cb0c3e18842da90c121a642348678ec1217600ac17590bf021e480c7ca8781294e160400080c11ba1000672e80010e8a434486a8e8509ce45aa170c4311e21054e21081bf03a207542e785c90c3e1884235805702a607d432a89810bc21ffc067868505c213d4283834526f63c44068837d07060cea283c5990b2e56448f992ef001e107c26a9357125513d62cc859721823afc17590bd084756448f9845909a90b8630f81d503a2054c3428981084211ac2cb85510a963d048f985110c3e108423585cb0b9a07542cb81d113023d048f984c90b9e015c0fa85e10ffe033c0df85c90c420d149bd8f11070610c43e382e0868b0d147678eb9260e3b7a1a2c2eb068a4fcc84d41538b9e108423580570b9a17242e585970a0e480c211842108d602c428584f5016e054c0fe85119d7e0bac85e41538aa21084235883102a616bc14581730a1b05f4767450b9c9a47cca518bc08a0f431476e84f91c9a035c7dc44f9a2360bac76e44f59d0e0bac7a444af895e3b9a279c61f021d13b610c82d326f513ae83a82eb1d6d13861368b1e89bf37343d08d4489bb376c3d08d4c89b337443d28d46892f11e42b688f90b5e165c24b800f23e613b4275873f23b511c68019007088640121a2c2eb22390cbe08f856906ea045471887170fce44548b689e08087047c2b4804301f20c84238832f068a1f7c3a2945e86d30c8c1b4445d889620d43ae884708364b2422e802089af0bac81b436b8cc60f7c1b587031c7e1772266c7a517d9132e29b8dc28993447c77082eb221113167c0916b0f35130e48e8b04896f1c6429944af85d64492255c0571c2600dc76544a38f56223a24dd3ff1e75125e2cc83df083d0d9e1b38796892b2d4c07c848f997603ec5824179a3f605e48f9448782fa0502241c5170a45120687290db05ce437a23bc6d10d9a1dc2236c28d021d117e1908120802719d40098111201d11762e480ca88b710b41ea445193224f0a224cec108730bac85d4437a19a42ec17390be88630d449bc44138ca2480a0b3c32d0342059a208c2630b1205b21b9c7790b1614a429f80ed85260dcc076440d82fa05cc768440b8552401a204c0ff019613f49b044078dae0082202ca7d03d21eea201c0c11a8d0ff67d68fb305ce3f021fdcf5907ef3d141738f4a8117025c98f88db03ad0166045805887e723a433f801487e3011421e928e87df159429c42b3856634fa1f6d14d05ce444a1a0c6b7184a09bc6b041518a72054415142e18be209dc2ca42b3816234d202cc431083d00060ba85ed00b218a4406930900024b32102c20520bd08f61828848840b08f483082b31d5a0bb482d83ed056608f48308ead00ae0c9482c82ed20b63914170842d087213540998fdd0b060812170c23d20c20acc756832520b24bfc1a042b38566415c17081bd20a50b8611e906107e20b841f9901485c30fbc02b823d20c20fec82c92e1280a419483182e10a1220ac2be846707ed0b861fd905925c2419402b83f1097e391427b82e120ce135c706846885c308f483085e705c21d1c36383fc87f70fc411e906105ce416c12483ff1e8d0fbe1f884bf047a41842f382b320ae1d0c3b2876b20ce419436383fb07dd0ff639188df2612) (ReplayFast.packedGroup 6 0x29e035877f00be028405386810e761e9c2b489ca814f01ac3bf805f01420a3417b92c9217e05cc2c5812502564092043c73b0e421a042ba8559023e1504373959d042e2882009c1930a06004a035c06b010e52040b6408781024e44035805f0de21674146894102da059406081930cea05142818203019a3f1a035c081272201ac01e853b0de101ae03580812722017c043872f0142181c378859d0fb211d41468941018220bc33a80a7135238b2053c59d01821f8406682671f39021e02f884d0d0e033431c84ff1f6901ae040842900be4b24234806b01be017c27f8081272210a496480a10de216743ec828d128205cc4178675224d01ae040803d26ba4af405086070b3a1f8431a80cd0d62099c0b98f9080bf017c3da808080bf01ec3bf857100e2064c33a93a500b7033428486391f8d016602c83a31e9a05a41859039203e289c16b832d1d620c0c817880d06a60a7440083bb2a5e074c0e28fd72092498480c405987463d340b482f1037201944a083bb06aa0df4817902526fa03ac0d98877046a3f5c78990191eee0aa40fd88b6808310b402483d5263d00d6882913905ce446a015d10f228e0b9c892402982fa256a000c5cf0052015c00085cd0b92172c30f86210b6a043c901802b03760704973805909920fac40188c70f0200d435081fd1be2190c5f587530c5226044bd808721d100d628890b88057188430f8001005217242e592030b9e015c2e685970ade00ac276805f00d6074c30a805b0ffe033c020937b0f32033401a82310426070c85e406b8c3e13b4014800100d64bbc73a811680d7187c276856f0b92172c90180290002173c2e686210b2e016426483eb0ffe1e04067804126f600543cc80cd0c6a52f42718fa080bf424485090a50f021d4c6b28df1213e09dc73a908b0706074c75c405b80b6436c88290b922121a840fe83ad0556039a02dc0370bc209cc8f190c903fa450202cc057095613248f182228083089c90181c30082437c88d911f0f021d4c6f886a1217a074c28640418c2a39348f987e91cea003c002827b0cf602d4a57403586a24552014c0010b9a17242e5861f0c4211bc0148041006a01640be805e80b311bc0dd92e700b2016c0358583087242fa035c5831d81016e90180d70b06062408c8ee725e21d4c3508df080b3160c7488fad05d63eca01ac61f08de172c01481c1006a160c85540358002187c2378029038201643a9803480b3160c84940358c42187c2e585c9005211bc90181d30382010402c908f006a3e2a02cc7811be21a8402c40418c3e11bc02085c90b9a029a02cc5832119010630f846f0082165c726802900b2016c02fc5831d75016e17585832139016630f846f0b921734235854d00d6016a020c0290c3e11bc2e680590382010202cc58321310106237817d008100a630f846f032e00ac2e485cb0002173431085970b06017c080802900b2054c96481899d92075c86e415388de160c90187b50312054a02cc0290c3e165c00086210202017c237858309da11ac2a685cd0b32166c16b8741236601647648e6521ba139c0ebc2eb21c106fe31a87a10e61054e23792031f46100c0608dd10f4a3732014c10100be187c2378583032e00ac2e485cb240600a4000862102a6564497787b5037e0b6c8258f771d5241343c080d30ea605846e841bf82de06267e780c11a121e74682416f9a46337c3d28d1e82a7187c0cb8621020211bc01585c90b9617342378583240611ac2a681190ea605f49788ed11ba235940b986030f6a0a2a08cd111224e0bac775410180be187c2378583032e00ac2e485cb240600a431081d31f2a04044d889ab0f3a18d2080c0010b0618840e990b3032e173c2e583a90862095ca0a816b09c60394031953a81cb4df49b895c680bf187c23781970b7a1724235854d0002173c2e688fd0f324dec125825103ae539c02d402b8002173c30f924d26f60a048dc805f03ad00a60cb861f08de00042e7826303ae00a401583a3249a0eec9bd805f90ee10c2015c61f08de17242e580010b9e098c0eb85cd0c42160c072805f1f9e00ac9bd40e588de029e235854d00c2016a02fc2631f9e096c1a0405ba51646f42274029832e188405e8029006b26c4015c2630002172430f862105c210c48dc82408053065c014802b017a0004131861f08de17242e59203006a4dec170843123721a845f587a1174d00d611680bd04c6065c2e785c904b61a845b88c6929ca1e8461140298b2e065c00085cf04c6075c30a861f08de17342e480290057187c01a827104ea098c015403584ea26aa015c0bd0002187c21891b901823512014c583224a443c02d90848003172430f81d500020394014802b01ae043c2c18ee68057039430f880f03aa173c0158eb300021a840148035037e07542e585b50c8207f43ff8803019e231c0b785870c8a16343bd87811d7900ae01480d7000100a607280292506075430f802b021e160c748402b806a039401492830002173c2e485cb0c3e00ac08785831f863f1c7c185c10d421e040fe8803118e054c2c3403581ca187c00080292506043c2c185cd03aa010406b8fac8053187c087803501ca07542e680410052160c87b40418b063b32014c5c90b9a039401a80290b06443a014c61f0b9617242e685cf0002039401a80410b0641b4ae686a10052)) (q (ReplayFast.packedGroup 6 0x9ec05495b902da05c44af82ba82e3188c23540a98152059c0b6ca15002502a608780d104f602a40b38125071207a49ba821b233e51340e580c502d211ac09085df0c5505a6009857b26ea101431588d11446177c27741678026160c09280d1021e059c271833b02fa3b1a0b3c013024a059c3b282d282cf0564009876105a5057e819903705ce4102092c27b015207a491283a904ad044e009856d024a04dc93a811282b309ec0ef41518b06004a068c0d1029f004c1c48abc8243004c2a88145085e3c72068c14503d20e941c4921f01a2053cab7410f82d2004a06ec0010c49017e1bc877906260a4c02f953281af0ea445240a785a247f4377408182e640e203dc61f1309009e384836e802705b406e810f002e05b40b8810f051a004c34386c127120dfc0be883f025653fc0ea8ea68027004c03d8171004e02043bc877f0242035c0538121819a043c0b8828d002e18e47c940dd821e079c0b840138026009e087802702e1030e4bf90b08027043c0098171051a0df4ab9401382e250241be810f051a080ca7f801302da033442a80af002e07245e04013821e02040b894090406004c2c5837d051a53fc3d684690efe05c403d81510186043c14680cd02fa0ba474781bd045d004e08780810efe05c403d940904060544009812106fa0e6408e863902da02cc0be85570ff256dc3e980f502ba025406e412188be048418d87ae82a705a4236414d82fa218a092c47f1091043607281a90c49039600091a880b31e2c02c889708d5037ea59937c816b3bfc1e8402d800200b2059c39b2435017e42087e6802f005c8ab805f01021dfc0b68171050a0dfc43894ff107e028418784870fba45b4a9e91f70b15017e00b91570d0e05c4142816680ab06fc4d8401780be005c02a8169019a02cc1c280b500e21ed437480e501be040618b83231a0d03960be85830e62335408e8e911eee018c07240df81be31341f08d0681bf05f406f811d0f42342206fc39702821f748b6815f0f4218d205ac05f002e002c08f80b30b0601540b480cd02fa037c05f87312a321fdc274848704c20c5c4d8823f181502ce02f8583002e01540b480cd02fa02cc005811f01be02fc3988bf72a320c74a6040b380be005c02a816900e21ed437484e3067602cc66a8d090f42341a059c0b3189a0f846a340b3819a06fc7d14055802e017c06680c1016603040be856b00be005c0b4856f08ce01c43da86e9016a040444580290ff21fdc13182670fa613a406e8095021a046466980551715046608e92a2821b01c402f801702d215bc2338d3b175201561748055295904060be8c25180a0c6c04340b5818205f42b5839728d6218c3fb826b09d202d418b811d028102d660a87a1182d02ce55c800b02e6160c7d94017802e05aa04fc7a1189d01662a7878c80ab15bc1a8835b053e088432786a911ea1e4a00bc05f08ce005c926867f0d521ab4146805d019a016403889b30b06115433a80b307fe20ac21b809f00aa457c06a88068167119c92686a90d5a0a3404f80b7294d027e1be818f0165016602f858300be119c1468989002e493433f8f4d0ade01640038009083e4e14414405980be119c03e811f157205f400b924d0d5a03341f280c524ce037c02c845506b9005e02f924d0cfe0a342338989002e01f405a809e802f152c7a6924d0ade11e44d984f7002e1f241d7841f092e001c384810c813f027c0be811f020245643fc87f70fa613a406e848711360c3c4734101823e027c02f805d249a02fc31a8ae529ae026c3f5805509d2239c187848681bf3ddc83b8e90813f017c2a5924d0cee0a3402e80cd0ade119c04f8b35186e36641ce80bf029a2eec4738583061e037c03e9245023e03b63fb80e789d2121a06fc9890f9225a417a94a6813f017c233828d1312152c926867f0d5a19dc1d18f4d019a15bc060809f016a01c43da8479136613dc00b87c918820ebc7e5841f092e0ed425b870910c902d6060805f249a19dc03e858f028d027e060854b111620e43fc84150f861f240a3807c80bf05c40b6809f00be0f24040405f88d2027c330805f04c605b41bf94ff2b7221540e586bd0cee03d4acb81e3061e055431c807b0026037c0a889eb0169037e2ab814500f60e7406f84150f92318405040b5854605443d8807102b2028202fc16d02e2004c2ab805f051a0dfc31c8469019a3e3c21e815d09523e5202fc16d013e520402f80810fc21ed438e8569005209ac1e486f080bf027ca4080130aae0f3c05a84690cc247740b880af1296113c92484150cee037c77d805e81bf20e41e48372816b027ca4083cf002618e423480cd0cc247740b880af129611b447383a3043e3e643cb87811f3a1d7c2ec92ac813f18e404f877f02da037c05a807b01ce017c2b093910ad605f42ac94ed051a229c3d840e786ee07940be802901c201ec2b586db0f9a14a43da84830b15037e3bf877904c606dc208807b05f2035e0a8831504ce1a54076862e816b209c8f68028813f004c04087050f6a181c3f086db04ce00a2043c56b023a530492c406ba486027a02fc7e107de0a8a02dd3710cd9004e03d817100be01ac3bf808709fe0e8c146817d032619d40098eeb06fe016c1dd8687037a5042043c087014f10440b8408780be140403d939100d6017c053935d019a18e47ca828d010d) (q (ReplayFast.packedGroup 6 0x4dec0dd4105820a123a085d0030d463faa082c2a501fa125205cc17302fa0544767401d836608441ed80c525ce0b7400e81fd08f2065c0db853308361074217810b002221441fc810f0d9602e494287b50209042e0d982dd02f603148f981fd1476075c0b541058676077200ec1fd0dea11e40d9819724620414161810b036e063c4b4832f018a007429983db9bfa39f41928e6a803b106c20e802107f200721ecc27d0bd618dc1d0918b13c50c060d4809703ba007c095830122ea1dc2081c3d9200503a604b80e9118a0e14081850487b30f947fe4261851a09821b8c43327910a76508812b053a4e3a021c37100850ed6176904086cf064c1b343ab97a22f3c3d08ba086bf13047674351a02e1b0216fc3510125097e125822c810b0544773404180820212107c02103660b7c1da820f06b20d7c12f42df9376191a145c17d1dce054476e40a3a3ea4b242cb83aa80a33ff42f282e71fee40047ea8fe31fd64b840e781c5200e3fc402b87550b720f6c16f880d1002478c0178f0d07b21a74802403380660e0c019815107da44a2019c0a307e600fc1fa912900fe489403180651f9244dc278904f215a5014028828b039e072486a908720d2203406a88011ebe170421e80331272055c808428ba26e43c409a901102e241fc3b8828b22a50fd60a89121014600fc2009315236e05441f992e1228a179402885b5007e48947df926700fe1d4434e83f5208e019487682df214d10060a880a3007e0fcc2549009244a10042f28fbf07ea43b409a9267208d0fd697091450ea216e40e781bd2196429c35183f48803054489040a387e60dcc0a880a322410a2e3a88051051608cc3c081731ba10fce89e815122990fbe0ac823087d71bac11943e78bea1724089933e87270e4c86143e585da3a6a080c1011a8e0c6c66a43e3823a2c321f0d4b312550b0610d82c0863b0c74350869b229d0f56973861503b50f460ed81e106620b0206ec5f501b90f2610c82550bb50ed63b38674875f1d9c30e8406874b12341f34399842210d407f435d86ba400a1c9d0bd05ce42e2195d13b0656447a1c1d121227a0b9c885437fa1360b9c84b4377a19a3b0417690be86e73bb48a682ed22510d6e1ad90e086df40e481a82e720910d767fe82e71fed07ae0f5835d04ba06dc17fd22103110bbe1348121086909a640583e310560f942cb82ef01fd07ae1ae81eb036e09a4211805903aa07340e990e300ae0d840c4852102b6059c4b280a91272018c98189e500fe0b440d5800905fe0eec1be80911ea10d860db836084d306dc13480ff10560d860cb896884d3048440541eb8142056c1c0836103d622fc134801f12550d86005842300b224e443b81d305790d760b991168227064c12b811286b743bc17390dc835706ac20543358eae16fc19a4357817a0af21a6cfff1ff20b9c8054345836e06221a1d039026a3ffa19ac69d05bd0c5e46a8c5304d60c5a052c0a510ea21fc8b687f106850cbe0db80dd01ca109a16ec47905b906560ca915f0dca024218ed0d10d26433a18bcd4d01620cfa02cd101222e0b9c897401380b2004a18ac32f00250c4e2768012860b117400943038812004a17dc36100250be6aeb8012847b08f400942f787e6004a174c41300250b8619a801285bb479400942d386ae004a134c269002507ae0f58012807300e400942cb906a004a15dd1a700250aae97e8012834f069c009424f849e004a03ec07d002506660cc80128307060c00942a9860a004a151c39300250a7e35c801281ef03dc00942938f8a004a142c34d002509fe1658012842b085400941ed83da004a139ca2f00250986422801284b70f8400942599556004a12bc2bb0025095616980128433086400942519572004a11fc9c7002508e655e8012846f263c009423585f6004a118d079002508be3748012845b4e6c0094221a2ae004a10ec8bb0025086e7838012842f3d3400942038802004a0fec5af002507ee461801283cf16ec00941e5ab8e004a0f1ce55002504be097801283af39cc00941cba5ba004a0dfd2f50025017602e80128377493400941b78ada004a0d9c4f7002506a627e8012834713ec00941978a96004a0c9c56f0025063e23380128313161400941718b02004a0b6c57f002505a62bd801282cf1544009415b8a9e004a0acc54d0025053e16e8882824b15e40094121846e004a089c3a900590346009854d0bea50ac8ad868c8153271400940a385da3b8a049d1150025011e00991570026011c0d08389028a1d6412a80932b8e4e6c009856f02b5024e0098093028a0e243ac83a90ade2af402381a304f606840f488092706028c1a792368127004c0a283890eb215bc02381a1012656e49c19236808f034408780470676059c0928159000202a409b80d7025502a600980d1071205140b6404782e202a40b3812501a2043c1c4804711a209ec00980d10712043c0a7812502ce02a40b885510ada161402392d102d2096c08995b927f20562089c10f07124dd42ef919f02420d3a023c0130ada07a412c813726ea062413d821b0442467c12d80471202044a0c4c4a1026e011c0ac9283022505a613f818911a2570c09b816902250626009827f047207a453e825b043a4fe4215417181a204ac0548167024a0e240a28137002605b616993830eb102a60098167024a) (ReplayFast.packedGroup 6 0xb0c16ec10f16910b0e16182dd05be0bbc3fa80f90faa32c4713925f1b2e37443998079139a2f3a177c2c3057e351c16f87f50faa389c8bf8d972b36374216fc01705ba04846e19159044226c216ec2c31b7653a43f3916d05ba0b7c5e783150f6a370a16fc2bf1a8e0a346dd82c329d21f9c8b6955f05bb341c26580b3036e4e944d842c3857e351c1bc83751ba22f3c0ad8782857f08846268395057e36ec16182d384b6341a161c7b5025e267c6e142bf8442313400b81211b8615a41358028855f3a3c7d582eb1f610a6600b846a8527185483e81fd2795099e133889b01322d02138c07104b9099e44d8bc680331d2c00c4081809a018c81a8081207245748244247801201c413f83bf00f908de11b8ba104d62daa11bc27104ce306a111c01123b603a20fec1b306c107ce0a88e9083cb084417780fe83c306dc050401d865e00720d5c6e50dc236f20d4c9b106461cc20d1c31b19ae3c8c66c419f844203320c1c19305fd04ce0ac844c820744ec88f82ed1dc103a60db831881730b7417c93030189024e004825880a3052c024c05d02d501166e78db903e62d1c6e68e5f25761242019c00907dd00662f1860f24e20062004c1a30526002200fc1cf00ce0d42004c01f0eda00cc0a880cb00a20d74004876b06561d943a1910307061b1c24584190392015a004c151003e00cc3b680cb009217943b5832b0b72002434787430c1e22e40678045037a0dfa022c01f0eda05443b2838303460112024c01f0eda1dac0198151065616e406580090d1e1d940d187430706178c30788b9019e06f484d80458032118c0af40338352007c3b68151001201bc01e81a3008a012498a86bb01263e040a8801f0eda00cc0bf409381d204aa019c151003e1db43b2803303460284260850c80df073c0cf86c2808b054400f876d034606a402280a302050116004803d02a2007c3b2876d034606a4050806f014600cc0bf813306bd002600f823703460a4c05c804502a2007c3b680cb03524c54024881506e2068c092800902a2007c3b680cb0092040c0d480970ed61d9410b81832782024a0bfc17f1d4d0026004882114364842022c0b902a2007c3b681a30352067c050804500e5060e31981050f4a22aa05cc0b904fe060c00f87650eda05443b581a900a20cdc0e481b500ae06ac18991b683570cac157835c830701140d1801f0eda02840a881aa8173007c3b68151051602e434e817d1db502e60d1827f02a2007c050828b0ed605f405c8dcf0f023b82068cb471b72373c1bc897280a3007c0d4833708c9011600f81a306623e9200fc151008a0144311801f0ec2000408980d104310146022805104fe032a028c045034641f40f0805102bd053e07d835c803f068c149804500de05440f09033008a01bc0a8818303c240b40f282990ec2007c0d481c10612411c0a7901c83cb0a641d681d32045078608f801f034609720c1c04502a201bc00f81a304ba01ce08f815e80df068c10d812a80a3086c7d2404583520544022882b10c20792022c01f03460974028803d008a054403981a900de46dc970803f244a499c2e9848d03060a0c35d867703c205cc08f80ba83c3047c82281dd0f02410a0eec2d303b30b645e840bba07640f47b987810c6901be028804502a201bc05d86ba80df014401e80450352025c037866107860782037c0450352025c0ee805102a20114361801f03460974123860104364784037822282ff0ed481b40bb80a201140b681250176068c0d483710ba605fc2d1823b088105fe326847702fd014602281a9012e007c0fe92e100a20b44a5e80f5035246dc2e9803f00ee05440d1825d00fe499c06f80650296281c0d5811f161e04f43f987dc8357047c820869d2085014602281a903fa46dc2e98073007e025c0d5926700a106ae0d481fd08ca025c0a8805725c206d40b2c1ab21d501460a8807f076605940ec8263057e1a740288aa5208507f60a881a3003e07f412e822382fa047c75341e583fa04e2022c1a926424c7c0228761003e05ac16f81e482cb019403781388177007ca184073834606a4051401f82ca01cc05d801f02a2068c0d48153027252cc80b81ba82cb02ec0a8822302ca032a14cd03309ae3a9a111c1a9012e02ec00f8151027241fc087817b822249e41bd829880e702ec00f81510352043c0b280730272032c088907f012e5752039c0bb02ca068c03981de8177068c0d4817b021e037c14e80bb097a073411140bb817605963b082168177068c0bd829d0352043c06f801f02a202ec03281d9012e059205dc07f007e02ea14ec06720f601cc488417b803e05440d181a9051a0a040e9829d021e05ec83e8164853b043c0d181d30352037c83e8223803e05440d493b3236e02ea0b2c11101770d74240813502bd007e0d19077021e05440d181a9003e04ac05d839f03fa0a740658767145a068c0fe812b073e0a7408781a9003e02ec0b282c32ac2054406582230ece4e740f380570ce206ac3f7828a858707f40d1812b073e0544146956306a64e3c31180ca82cb07f40d1812b073e043c0a882c3051a558c0b2835307824e3c165844b019614b420d859f0c2e0eba161c1fd034604ac0a895610346007c08783c1060a079c37b885b0ece0c0a0fec1a3003e06a498f8300831f49540dd85a705fa164a0bdc1a9236e)))) (q (q (ReplayFast.packedGroup 6 0x48c25d4175818a4df403083fd00ca01348419123221a412485481750b8e00dc2f7880d1026470c40085e1030e07d415283b3090a0f74210959f02360fec0418002825b0654062818d039e07140dc835b025a41dc0d441ab9ff20b9c7ff412d818a448c841910d201642a445181350ffe412406792671d620b5c0964081832a03140c681cf06b6020483b81a9209204d480541a983520b9c1a141a9a06a04d47fc4081832a03140c6930326fa073c1ad810f002252cc92f80a1023e41243ab808083331b2c0df419582a201ca0c6c07302a210da0bdc19b0f56457a03ec17b1e9101ce03e80730195061607581838512093a039d07700e505e60bc807c82f73d4c1738f4282f305cc0194153812e41fc0bd413f802e094a08cd16b1cea0d1208bc1bb042e19dc38b80ef0065042e0be904120ee3b6a06dc2170e2e06ec33b80db198632cc077c569018254f492387f90a324caa06dcccf0f6a31e41cd8cb3256602d63fb84e902fa0462036c0b500da0ee405a806d04c603bc004810b01b601b414380b481df01b405a80ef050e02d4085806d04c6036e0c180db01e503be05a829901de01b40e9811705aa085a077c299027e03bc004912e81df0a6409f800901de0cfc34e913101de04fc00480b500da0ee43bb9339037504fe03680b5050e02d4036810b01de0cfc0a982990ce202dc0c180991ea61a747aa40db81320dd40be80da821702d4036815301de0cfc59f879d168101b60368179016a03bc19f8299042e043c1d18939027e06141be956107760724199894526b604842af81110215061603680ef067e0a64338818304ea430c34e90c4830703bc19f8bc70f3a2f1209fc19300e20a1409f406d82f202d40778299039a07040878939030619c41648bc7042e00f447b806d05aa1d6c038891f1d89060e1be818480db0cfc13a8001007a044c77d806c82f303bc19f829902fa3afc0bc86a10d363b741588ede82f33afc3518eda82bf0a3419983c7051a0dec1dd8359097a081c0e6929704a505560f5803281df02d414682990376043c34180ef0c2a41541798f41178103be019822101de01f40b980cd01823ec2077c455021e06ec146899b0242123400081110abe0d7205ac0ef016a05f40aa822103260a640cf80551d1e07540e98fa100023e4c1d682f70cde334a0aac29901de02d40be81550442064c17f80cd00aa39d410c8e8f0d0618520aac14f02fa08840c982ff25fe00cc06680551f623a3c0b982fb04b9053e06582211f0a01540a0cfb71f560b9c7d8413f801220ac02c830b04f20f2c223876e81df002414c8182816b0cfc25188171a7902a62ef896c814f10b4299845b270d00f607280dd043100e6261870f14622c0a019c0a700720a3401e80330e86005c0dd821700ba14144cd8e75091a115400080a90cea06ac19540a9802e00e4146803d014e00cc3a185050376266c24682171cea043c22a8001022232a40a78af8814f00e400b812103264e940dd845500fa19dc0538bf7023e05f416c924516fa1fdc47384e91315029e01c82170e2e005c090810f04a201f40198321014e027c09f8a411615029e0c9828d002e0bdc1968001091a120204fc11f240d00e60b5809f002e00e40908d410442306c0be819300661d0c922811f0fee13a40a0813d0202029c07a82f7070a1c2450240398072027c110817d007a00cc3a185050f6a33540548b1902aa01540599327023102a604f80330e8600f428287b5020234fc01c817d12e60d941bc94711a91027e01c816b02aa005c0c980330f42027c05a80150332002c33b81dc813f00e40aa809e807300f40198743002e05ac01c8221019a015405480ef001614141288e6103320a241d2812b0202047c81682af03aa057a077c16b01520e2400b80330e8600e41108055019a048411a80b505663eaa05ac7b5013f088404f80328153005c0b580330072088405481210f6a02d404fc7a1013e096c68440b5846e34fc6a48d3518360f4c5d040a9846e1d0c02a800b07560da46a48d35103a306a01cc8fb002e051401e80330e8606341178251007204ac0058505023e129c0af40a786460c8463e403d8066029c0db81e3002e0484134818902ce0a7c3a180a9016a00f40f240b58e86019c8578178815306dc0c4922102ce0484154823d015201642119267260627940ea81cd12724b4416891351ea255840ca40a7802e02d4ac880ef043a108c0ea81d3039a070400090e310ee3ed4053810f12720d5a053c03306420c8c3a1810118fa06a405393bb09721b2c4e140ef81de005c0c140ef816a06ec00b85cd0d4e0bbc15140b58326028e00b818903c6065c0f2826920fa0162019c017057e00cc0a58071014656447c0825302d5028e15f8033029601c417c86230012005c07f80ef032e0b841ef816b051a0ce405a403d802e47ec8c392ef07c100ce15f8009007a005c16181670312078415f8009002e12fc16f82bf014612fc00b80090586059c01982e10c460e62170c01700120aa4170897122ca217417e83a48067005c01940a3897e0be4051862301df005c00480ff007e03bc8ba82fd839e1dda17cc009002e0b7e044862300b10b0e0b58017001200f4146810f00e2028416182df16860bbe0cb823085bf03f44938af88587043c0be811f027a1f748b6924504422b9215fc2bf1a8e) (q (ReplayFast.packedGroup 6 0x5a49af8337005d000e13f81030076000c010833700960b04116404b80120314023804b04be076a010c00904fe040c01d80c507e2000c19c833706620a6421d80810042013421d833706721d7c119838f2aea095a026c009018a0a6421d842d07e21dbc2eb80a91c8e01340fc40a980960e3c0d283d101ed00861aa8337067209fc081824504f6092c1c78e4b2a920fac11982b70041020600480310152090c04040a9801248ec43295bd0edd020600480c507e2005c04084a107a202a421d8963280219c2054c00903fe06bc10a81b4810351348cf804a807721dc081827f0006073c19c8337037a07242188109280a53cc0b58081007e01fc0318009028a059c0ae816920fe02a43b7803b0531020621e959e8007033400b827f0206002400180c500620a6421e8169294e0ee4147816b066e0204adc4003802e09fc08181c9039e0ce42358017001201c40019405020e10f40ff821304ca433434e90ce821309fc0818071001d041e21d895c805f27743b78071005d040e0388331067207543b1800904ba56440be812b045503c613c8036814f4c8ca0e8017001211ac21d81a703ae03c40e6803f049a029c10f926703fa02840ff82650d42047c82540f1802e50740b88169008211ac21d81d7085a14cc991817102d250740049287026e03c408181ad08f2139425e810682073e2498240a782d207540ac803f049a499c0fe80a1116a24c472e80a681e711e40d9817d05c607f41978ee481b315a408f80fb0a860c1c19e80d92bce1d2408a404580660112075c0230291036e0198d44802b064c00a40d3854e4562067c19304920ffc3c9402784da2c82000c0cf0e8600f43ab8001019e034c09081b3032e39f43e48027085a11aa013c00101a61d340d98757229a1d4c8a581971cfa1f2423c87b50e8612d406d810f037618c4013822281b71ed4271810902d5034e06780010f6a1d4c3ab874306360c84069821700ba06ec075822701e64dec8e380db09b600f419591b7020503ce10b83a3037601743da81b7007a11ac9bd8159238e452c74089a081d702343ce81b511c6304a046c08d18f1036e113937b019a471c05f8fc681a70c6c19180cf00021ed43a18cdd09c61e7467081c707220ea4602826f02fa4a7c08040cf80021ed43a180cf09c61e1c00b812104421d4c3a6875700aa03347db8fbf13ca3ef2067c2210f6a0c3c087828d11ce01741de803306360c8463c8bef15e22ddc2a4856b08a102364718c16800300043a1808d019e085c02e81bb0332028418d83210cee034c3ce8c7903e2238c5cd82d9182d034e0dd8677036a07c44718b9705b2304a067c323011a1d0c27180cf038e0e4492f874d0345033e0008323063633843ce8cdc811b023406783a701a609cc0b5408d8002033c1d381c7052e064c00a812f0e7a1ce43a9874d061e0c8c046816b052e05141c28109252a48ac0c88329158648d2046c74301b61e7426e8d55041611d42a08569098e023444a8b1f107a0e149da80f523fd036e6ac8d5108ea577492340d9947a1f92069c0010e860c8c19081ef0f3a3222067c00100ba0c8403580a10e9a033c3ce894100ba064c00a867701de55840ec80f2819f064c00a89410cee03bcab080f305b22f32035c743036a1e7406d4001819e000408b80a080031d5c3a9874d0e8600040bc822106460c6c035400182f2064c12880010146003c9b3912a80d73364602811f00d64912000c19300020bda067c05d0e86005c0fd850524be1c14271408d8a6a1f9201bc037001e02340728216811b00dc10b800f03a600dc0878001039a1d6c0f3808d01d6033c33881ff04ca0c7408981d31f0a4fe415e40cf801e00dc087808d01d600040ac8193031d023677d8037a0ee003c00081d5019e097400781c1039a074c095808d207240d48129019203e0b9401b85c7207e034c40688010b824b8c2f0904b1e2607d421f959e81a7070c3bd82271e6d033e10d810c810740e475482eb2069020622d849e809b03fc10180a1002e0134235407392c637fc119842d00e5013607f8169018a10b40ac8031097e01343b780738d9a175c29984ad0475013625f80ff06e6031421d828b009a0834097812a809b1d2c34e840d1b9900be017804d02fa3b92030c7ab1a910136017825d02b203fc007843d006210b4299871708e610ec145804d02e63b447a580d901a60ddc7d980cd20ba4cda026c69d1a8a0e5c207403b82b2029a018ce7d1ce20bb46fe402f801e00bc0a88125001214140cb84a7093209740b5814511f614cc08f80310ba611043354031851641dc821402f8012141400784a702a218dc119802f0886040c12e9077023e4112017c15104ba047c085400f80e60544001c0c500560974001826301420e04aa28fa50016003c1a6836f026a0f8c1ad80f906660474638402b818a41dc08f836e801f000c00780c526fa01841fe815701aa0fea007c0c526fa00440b586dd000701cc0c68195018a020412e812d038a03149be80652606073c1ad8175001e000c8fc87b705ce4272007d03905ce40d2001c0cf117203140e7835b260605d49be800f0076000c1fb8f2d005616dc01785e50eae4c4a017c0c526fa019487b83352139000e40980c526fa01841fe8065009a020c01790f7213a00c40bb811b000500be041880d05ce42648368177005e) (ReplayFast.packedGroup 6 0x1c1474037800e0cfa01ac00718d100ce6a3856b092630940578012805f004465c88e318a900b63698f9e8057001c6a38d61059a4e64a19402183260e2c23c81b302b6014c09685a302c63d7200fc0b9001d0076003847903fa007200dc00720fa00da002d5910036007c0028255000e084c1478204800b001c0c981590b9a4c7ca3e811304760014109828f28520b1c860401f800e0f2200dc00701ca18842fb821b0006095c109828f0116081200cc0032b2245ac02640178326001c171802d000243ba009c2c5008d001e00d80130032001c097863c8027008400b81790142007c83b8013023e40da00fc193003600840508179002e4e9410b80812492067c12881250256047c05d86a702fd001e00d810f000e24e400b817d003e05e41288ece803f006c0878007016e006403d863c800f006400b8007024205e40cf8bc1002642f47a480d51f61004e00c8017003e0a72003c19f0036006409b8021021e005c5e080df02be001c08383ff072601f406a8140800f004c01086750036043c00b80191782037c00381cd03aa015c0618153000232e2010c05d003705ac010801b0055008600d8054803305f4003828d050605ac00d801904c61a3c94f810280330e5c44240078066114c0178019000e186430f8033004205b401a80390836013a01cc193002e0aec31b80ea806b064c010816d005e001c01a80390c6e048c011853309a2086201cc193006a00840b6802f0032001c30f8033090a004c00b898902fa14cc269847d028a01b40588ecb01be075449c88a9093500d60c9802102da005c2968531006a045c9ed85a905ea109420f4035802e4ee40478ab3084900860108017006900be0108485002e00bc01ac21d02a9008600c8485002e008401780888043008400386190066121400b91fb0c2a4bbc72694b31e8204e40e88bc0804300640038033002e47ec010844b021a542c0c981cb0c32056430f801703c604641074021800e187c091864d10d100660c98007090a202ca3e80210c3e00640f189b3005d008600b841b0c9a04ca00cc03302d5001e01984850042001c415803f262a09840b540078066121401080df002e1a3c003835d1fee400c80090af25ce216c18f90091fc600647ea4007832600cc01080651272121400b80fd00b600d40ad8259005e00e430a806700c6168403f9431000e1e7a01cc01700fa1e1c048403580ca03ec019805b033a00e40108939090a004c00b92c725d2185401a807d00da18fc133405b807200cc01080651272121406f801303960ab433a92d303160b3c0b5403980ca03ec07e8033004224e424280df0026005c02d828903963c0c2af80390162442202dc485002e019401980211272037c15a80910452057c02d40658042019430a90af0bfe0862032c017006600840c2844b0cb20b2c316804f001d018e1ff813e80b7004c133915f0f42066a027c9b302d500860198021027e05aa010c05b00661214010837100c50086010848500ca064c017816d012e005c98a86ab27920014027848902910196019806388a60422010c193002e008202dc1930066121400b8211019605b401784cf00b614c4973806305e64f6c00284590306542c22586ab03be076c0b583331d25018e0c9801701960844242802f09b61e4a02dc0cb0422016c73b84d480b713546fd83251cd100ce242803300ab064c00b8259045e00ba019c4850057064c01993a5019a005c0b38189010205f4087801300aa00ac7478385019e016c03280631f0e3dd40378fa105b600044508c1519be09ac94f406f8026005c03781d5029d055e1198470803f075400f406f83aa01ba0a9c18102c901663058058828b056c14d4137802e1e3a09ac1670d9102e60d980b880f7005c03d412f802e1752096c1b30aa900ee004803a824b00440cc41138442044a091c6a707cd046e0cb836a822f005c35f410d82b2456a085c0331b81042600b86c2820f005c3604103806636e207fc033179903c60198d0481d300cc62540a980662d1a053c0331b9d028e0198dcc8107056c49f408183261ed417b861f01460e9c262800f005e005c246828d003605aa009c1930012078c009407180121dca026c0090ee901060ac844e8057005c271833b1f41006e0c98145003606cc55381790012043c00b822104a2033402a8fb08037064c0b380170311004e0c98017050a006a008c339043602a410b81930022004cad480a100820a1400b846b032e00243ad916b005610b424e8533023e38f2008c01300821c04004810f08f207f40748011026d01060388193002600243b98777050a56a4050916b009a04dc08f8e3d0082020a026c193002600243b987770bee0a1400b81d3014e03c2009c10f009a004c311808101be52cc0a9821b23b6002430d80710142473c465808302e6027a040c08101ef086c054c071025502060268009026e093430d807101e1004e02681e70eb6002449a819303ce1bac049838102b6004a026c0090eea1ddc10d8071025645ac007907f0c2204da025c275069500ee0018776805f0024282401b80e2006c17c402183c6079200dc0030012202c00d877680070024081827f000603fc02c82ef00120fbc4154003804205ac001800904fe040c01d83b90532031421e94a68043043c0b3827f0206002401d8031018a005c14c843b085a))) (q (ReplayFast.packedGroup 6 0x1e7400b8b18803b000c002812301ca25ba00dc38d0716067200bc10f00ba2d2a006c0030ed201440dd8677001a0084000817d002e029c2a481270cf2016c47180e8802f000c002800100a2005c006879d000e006c05087d1023e039a00bc005000600340a5805100420dd400e80450206042c23d8016803b000c006805100420dd43ce8dbd01b211ec00e4021800603fc3ce8bd08037029c5e8817d013209d4071401982a23b92007c0030f561e8401a400d956e000c006814b001e01b400980190f3a085c0dd87170cee006c6278635040209bc2b488e5003b02843da8d08803706ec10b837d00350066009837d001a01b40a580a729ae1f9c10b81bb22da006400dcba504fa033c4c49569005a1d6200cc0e9015e491405980a1002f1ed4078400f801e017406d400f810618dc1c5800d00ba08e469a81291835003600280031c8e003401e801306fa0e8c10b81bb0bfa003c171817d002e3b941dc8877039202b405c400f80060014723814b002606ec10b85fd07460df4006803d01d60004053817d0a920344093805b003202849648367023e003c0188e3c803307f438f4013800a004c08980a68027004c001400d829600340b540138f3a0182006c0031c8e0df41d1828707760ccc00680a1008601aa006c003000a0e8c1be828707760ccc0a895610376085c2fe814b0002391c0908737007a00244ef811109621e7408281168013000c02d817d0542049c2a4807a800b1d0c001c00900ba003425f8009000a000c2b4811f0026028c6e88b4906f2085c0dd8717022a36ec00c87e70fda45b440d87cb248a45642658347189a02f439c86fd003601b41048bcf174a0bc438d401b8012085c001800d097e0f7c01e916b001d0066001800d001200145a48569014601e43999533012a2f3c65883d902fa124c6264013801a0304a9e87f90f86051c00480118cee06ea004c16b000b000c08780050012028c26c838d047208fc1698c4c8013043c060800d0ace00141cb817d029a0eb40694005800600346a38063080645643fc886f0f8605f40b981470d2e0092001c0030022002400684bf05320064009809301fa09a4211805900da01dc4499101016204aa001c0110006004c00280cd0436002400684bf01ee091c04f8f768027003425f801904ae09541168621007604c400740058c6a1cc43d280ae8007000c004815904620044aa49431000a1be47d782e9007601c421785f701150016008800902b250c400684bf046201cc00d800d097e0064008800902b250c41188073001e391c002400d801a0044138400d801a0284009801d021e1ed4040807f007e028c2b594331132158c3fa806700b61f540fe803d0e661c7c029401d803a009c01580c10ad600841b6839b0299008600e802b021e00840178b5f00960e6c481402f821e15ac060918f15da085c3da871716220f144718b02805700846e88c4d021e085c3da8b490e2e341c2a4839b023a268c4718cb08043009c00e80bf00422f3c6e8918f05b900861ce80bf0041009e0138227019a02fc00e8287021e00ac31b802f0cce06c2017c06d1ca62242015cf990d261a747cd80dd1f2d009e0158287004e00ac1cd801d01820082015c37d005618dc10b81bb0f6a1cdc60a8f1101910076350826f04ea00741b6802b86fa043c10b81bb0f6a1cdc5888d07182a0324052885700d900761378263003a009e6e88c4d0742238c0878cb100be2d2200ec11d05ae1a6c13786a1286603042b587f50ff21fdc3ea87c309d2488c230810f00da1054287815902fa009c8a8802b005e04840d981fd003a10ec042402b82fa03ec09e402784c61a84011827504de2bb40ce83a111c60df40f487068027003405087b5024a1da401388a100ea1364a1980c10ad61fe43e9801302fa053451a803301a9004e092807509b20474036802b02c2027400984cd1751004e1c4806d00ea047400987a504b637446358161018609ec04a80ce8027351c0b08445012a004c612402b824a01d413b80d50212359402382c5012a00aa010c56b0299003602e825d001a01d43da8080801b003401c80830716194c3328021047221a405589b1047250ac06682ab012204d402440918532050201cc7b5001a056c06a80d726be0e3405d8091047202dc10c89b1019a00e42688f9481af03540bd88a12906365c5e78d471a0e2d2454b8e67189a0c4411c8387196100360be87b51c8e0354450929f179e351c0808d072a72047412d884f189a13a411c80d7001a04ec1c6811b120a32c2079c27506ea026402583b70f7100c61128030800f001c0794027800e009a039c19300e501ae003806a8257001c18b40dd800e0372068c00701a1024e0c98092807b001c01e4125800e05ba091c00709c1045e00381568227001c26f410d800e0fa2084c007068101d60038074820f001c9bd40fd83260a12075c00703d90396003826c81ab001c12040cf800e0d3a061c007076102ee0038dec8173001c15c40b7832612ca055c007015502be00389aa812f001c1eb4091800e1df2047c1930959022e0c986d08113064c70f4081800e347a03fc0071be101f60038b0e80f7001c690406f800e314a033c0071bb501960038d1280c7001c6b0405b800e06d202bc00716e101560038bea80a7001c5f4404f800e2c7a026c00715d500fe0038b5a8073) (q (ReplayFast.packedGroup 5 0x1d2c3a88ee31dc204641e6917501950026002800d000221dcae180cd001605f40038349006e052c0b5815100d200f400180190e961d447768eeb14460314216808f22e900060be800d018200040f98e8e8003000c005800d01820004003814b001e3e840b5832d06660174004400f80060014005817d001a030400080d3010e001c0a5816b02a23e8c196833303aa019402d88071f8207f407c86110526037c0d54007801e0044009800500061a84131802304de005c007801500360df43ce800100160034060817d010e034c0508007074603ac3da8363011a248468740138006004c00b806d001a03042b5801d012a007c44388d310e6118420a82e302fa1a941938637079e010200fc00d01821f5c0be80e0803b003400580c10ad61b143dc833d29110056006800b018215ac04c80f304ea005200dc003002e003c3ce8001001a085c0dd87170cee05f4077808701421cfc5cd401780a2002a00ac7910f721a4c8d040138016003404d80a50d261a840a1400f8ed2002e005810f001606ec33b82170e2e003c00680c10ad6004c00a804d11160e743fc88230e9e06740f8956100b60f1403e40158016085c38b800f001a15ac14088e300b60f1403e87b50c4e55140d082950861004e002800b0376085c2fe805d0d96004c344828111c6031c94295230cea0f5400f4013800a002c0dd821707460174007800d0ad6013408392ad06f60ccc01482630775003e00581bb000619dc3ce800d001615ac02e82170e2e003c07780a10f6a2c4c1e288e31609003e006856b15de09bc014400b801e05ac001879d0f5600340008013001600546704013871a08fc001838d0f5600340098e47002e2e2c11c8e011809005e001800d016a50ca009c003071a1eac000800d00260056a19811d01d9004e0068cd304721114602400f801e013c005807d00060004005810d001a03b4a19400b8006000400680c10f6a002c0be80d2801f000c000800d072e51ac3d0916d10963924007807d0026000c006946b0ff21f0c060856b0f6a0e9c00a800b04e619dc1868055244603d4adc80368027007400d823e801f000c0008397001a51ac8b6884b1c92003c00e801b0472096c026400f800604740008397001a51ac8b6884b1c921fdc41d87a104b6004c02a800f0a4e095414894b88027000c12d8001072e0034a35916d10963924060856b071a4d7c47d82390ba2015c33481f70ca6105c044871711ea0f14005805b1276497c037400d801a005c087801304e60e9c1d48021012e036c12d80e88043000c3d58003001a005c0878001002609cc1d38cd5023a0ea439880ed0165005e00180a90f56) (ReplayFast.packedGroup 0 0x28007001600340be8349006e056400095c310ee002401e80031db6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38959 : (runProg 6 (evenMask 217) (s38959,get4 s38959 0) p38959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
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
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h15 h40 h44 h64 h72 h76 h79 h80 h84 h100 h103 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have good : Claims4 f s38959 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3489,(R (R Z7265 u40 40) u44 44),(R u1 Z11 1)⟩,⟨Z1112,Z4526,Z1112,Z1112⟩,⟨(R Z1815 u100 100),Z5518,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2614 113),Z6034,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3680,(R Z7544 u40 40),Z194⟩,⟨(R u84 Z1232 84),Z4655,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R u109 Z2128 109),Z5602,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2817,Z6662,Z2817,Z2817⟩⟩,⟨⟨Z484,Z4130,(R (R Z7741 u40 40) u44 44),Z484⟩,⟨Z1406,Z5123,Z1406,Z1406⟩,⟨(R (R Z2290 u76 76) u100 100),(R Z5681 u103 103),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z2988,(R Z6894 u44 44),Z2988,Z2988⟩⟩,⟨⟨Z883,Z4395,Z883,Z883⟩,⟨(R u93 Z1530 93),Z5437,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u80 Z2476 80),(R Z5774 u100 100),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u64 Z3169 64),(R Z7087 u40 40),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3538,Z7332,(R u65 Z34 65)⟩,⟨Z1145,(R Z4555 u100 100),Z1145,Z1145⟩,⟨Z1924,Z5537,Z1924,Z1924⟩,⟨(R u84 Z2669 84),(R Z6138 u40 40),(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z272,Z3737,(R Z7607 u40 40),Z272⟩,⟨(R u93 Z1299 93),Z4694,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2172,Z5620,Z2172,Z2172⟩,⟨(R u64 Z2855 64),Z6760,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u12 Z522 12),Z4163,(R Z7774 u40 40),(R u12 Z522 12)⟩,⟨(R u12 Z1429 12),Z5145,(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),Z5703,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3021 u63 63),Z6956,(R Z3021 u63 63),(R Z3021 u63 63)⟩⟩,⟨⟨(R u84 Z967 84),Z4423,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u93 Z1581 93),(R Z5456 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2511 113),Z5799,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u64 Z3277 64),(R Z7120 u40 40),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3589,(R Z7371 u40 40),(R u65 Z66 65)⟩,⟨Z1175,(R Z4584 u100 100),Z1175,Z1175⟩,⟨Z1967,Z5556,Z1967,Z1967⟩,⟨Z2755,Z6270,Z2755,Z2755⟩⟩,⟨⟨(R u15 (R u8 Z309 8) 15),Z3800,(R (R Z7660 u40 40) u44 44),(R u15 (R u8 Z309 8) 15)⟩,⟨Z1347,Z4723,Z1347,Z1347⟩,⟨Z2209,Z5640,Z2209,Z2209⟩,⟨(R Z2891 u128 128),(R Z6822 u44 44),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4329 u100 100),(R Z7809 u40 40),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1470 29),Z5163,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2335 45),(R Z5726 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3049,Z6992,Z3049,Z3049⟩⟩,⟨⟨(R u84 Z1025 84),Z4460,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5476,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),(R Z5824 u103 103),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3333,(R Z7152 u44 44),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,Z7506,(R u65 Z115 65)⟩,⟨Z1200,(R Z4623 u103 103),Z1200,Z1200⟩,⟨(R Z2001 u40 40),Z5577,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2776,Z6478,Z2776,Z2776⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3860,(R Z7698 u44 44),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨Z1380,(R Z5105 u100 100),Z1380,Z1380⟩,⟨Z2229,Z5661,Z2229,Z2229⟩,⟨Z2959,(R Z6860 u40 40),Z2959,Z2959⟩⟩,⟨⟨(R (R u15 (R Z746 u13 13) 15) u16 16),Z4360,(R (R u15 (R Z746 u13 13) 15) u16 16),(R (R u15 (R Z746 u13 13) 15) u16 16)⟩,⟨(R u93 Z1496 93),Z5418,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),Z5747,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3086,Z7028,Z3086,Z3086⟩⟩,⟨⟨(R u84 Z1041 84),Z4500,(R u84 Z1041 84),(R u84 Z1041 84)⟩,⟨Z1756,Z5497,Z1756,Z1756⟩,⟨(R u49 Z2576 49),Z5854,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3434,(R Z7208 u44 44),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3496,(R Z7270 u40 40),(R u65 Z21 65)⟩,⟨Z1119,Z4534,Z1119,Z1119⟩,⟨Z1828,Z5523,Z1828,Z1828⟩,⟨Z2626,(R Z6074 u44 44),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),Z3707,Z7559,(R u65 Z226 65)⟩,⟨(R u84 Z1240 84),Z4663,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2154,Z5606,Z2154,Z2154⟩,⟨(R u127 Z2828 127),(R Z6724 u44 44),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z504,Z4142,(R Z7745 u40 40),Z504⟩,⟨Z1410,Z5129,Z1410,Z1410⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z5685 u103 103),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z2992,Z6905,Z2992,Z2992⟩⟩,⟨⟨Z908,Z4402,Z908,Z908⟩,⟨(R u93 Z1534 93),Z5441,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2492 49),(R Z5780 u100 100),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3207 u125 125) u128 128),(R Z7100 u44 44),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3545,Z7340,(R u1 Z38 1)⟩,⟨Z1149,(R Z4562 u100 100),Z1149,Z1149⟩,⟨(R Z1948 u40 40),(R Z5542 u100 100),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2682 49),Z6170,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z290,Z3758,(R Z7612 u44 44),Z290⟩,⟨Z1321,Z4699,Z1321,Z1321⟩,⟨Z2177,(R Z5625 u103 103),Z2177,Z2177⟩,⟨Z2869,(R Z6772 u44 44),Z2869,Z2869⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),Z4174,(R Z7780 u44 44),(R (R Z560 u76 76) u79 79)⟩,⟨(R u84 Z1441 84),(R Z5150 u100 100),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u109 Z2319 109),(R Z5710 u100 100),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,Z6966,Z3029,Z3029⟩⟩,⟨⟨(R u84 Z971 84),Z4434,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5461,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u113 Z2515 113),Z5807,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u64 Z3281 64),Z7128,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3613,(R Z7377 u44 44),(R u65 Z70 65)⟩,⟨Z1182,Z4595,Z1182,Z1182⟩,⟨Z1972,(R Z5561 u103 103),Z1972,Z1972⟩,⟨Z2760,Z6366,Z2760,Z2760⟩⟩,⟨⟨(R (R (R Z348 u72 72) u79 79) u103 103),Z3818,(R Z7664 u40 40),(R (R (R Z348 u72 72) u79 79) u103 103)⟩,⟨Z1353,Z5090,Z1353,Z1353⟩,⟨(R Z2213 u44 44),Z5645,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2916,(R Z6832 u44 44),Z2916,Z2916⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4334,(R Z7819 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1476 29),(R Z5169 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2339 45),(R Z5730 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3056,(R Z7001 u40 40),Z3056,Z3056⟩⟩,⟨⟨(R u84 Z1029 84),Z4471,(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5482 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2549 113),(R Z5829 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3341,(R Z7156 u44 44),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R Z7514 u40 40),(R u65 Z125 65)⟩,⟨Z1205,(R Z4632 u103 103),Z1205,Z1205⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z5582,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z2780,(R Z6538 u40 40),Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R Z7708 u40 40),(R u65 Z434 65)⟩,⟨Z1390,Z5110,Z1390,Z1390⟩,⟨Z2235,(R Z5667 u100 100),Z2235,Z2235⟩,⟨Z2970,(R Z6865 u44 44),Z2970,Z2970⟩⟩,⟨⟨(R u80 Z819 80),Z4371,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1502 29),Z5422,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R Z5756 u100 100),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,⟨Z3093,Z7050,Z3093,Z3093⟩⟩,⟨⟨(R u93 Z1070 93),Z4506,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1762 u100 100),Z5503,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u49 Z2586 49),Z5860,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3452,Z7227,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3503,(R Z7276 u44 44),(R u65 Z25 65)⟩,⟨Z1133,Z4539,Z1133,Z1133⟩,⟨(R (R Z1843 u40 40) u44 44),Z5527,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R Z2651 u20 20),Z6107,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z239 65),Z3715,(R Z7580 u40 40),(R u65 Z239 65)⟩,⟨Z1254,Z4676,Z1254,Z1254⟩,⟨(R Z2159 u44 44),(R Z5611 u100 100),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2841,(R Z6741 u44 44),Z2841,Z2841⟩⟩,⟨⟨(R Z508 u76 76),Z4148,(R Z7751 u44 44),(R Z508 u76 76)⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨(R u45 Z2300 45),Z5693,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2996,Z6920,Z2996,Z2996⟩⟩,⟨⟨(R u84 Z924 84),Z4407,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1553,Z5447,Z1553,Z1553⟩,⟨(R u49 Z2500 49),(R Z5786 u100 100),(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R u127 Z3255 127),Z7109,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3566,Z7353,(R u1 Z42 1)⟩,⟨Z1158,(R Z4567 u100 100),Z1158,Z1158⟩,⟨Z1954,(R Z5547 u100 100),Z1954,Z1954⟩,⟨(R u113 Z2719 113),Z6194,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3763,(R Z7635 u40 40),(R Z294 u72 72)⟩,⟨Z1328,Z4704,Z1328,Z1328⟩,⟨Z2182,(R Z5629 u103 103),Z2182,Z2182⟩,⟨Z2876,(R Z6798 u40 40),Z2876,Z2876⟩⟩,⟨⟨(R Z564 u79 79),Z4179,(R (R Z7798 u40 40) u44 44),(R Z564 u79 79)⟩,⟨(R u84 Z1448 84),(R Z5154 u100 100),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u109 Z2326 109),(R Z5714 u100 100),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,(R Z6974 u40 40),Z3033,Z3033⟩⟩,⟨⟨(R u84 Z1017 84),Z4446,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u80 Z1638 80),(R Z5467 u100 100),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2519 113),Z5812,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u64 (R Z3286 u63 63) 64),(R Z7137 u40 40),(R u64 (R Z3286 u63 63) 64),(R u64 (R Z3286 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3617,Z7390,(R u1 Z90 1)⟩,⟨Z1190,Z4604,Z1190,Z1190⟩,⟨Z1976,Z5567,Z1976,Z1976⟩,⟨Z2768,Z6414,Z2768,Z2768⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z3830,(R Z7669 u44 44),(R (R Z352 u79 79) u103 103)⟩,⟨Z1357,(R Z5094 u103 103),Z1357,Z1357⟩,⟨Z2218,(R Z5653 u100 100),Z2218,Z2218⟩,⟨(R u113 Z2933 113),(R Z6849 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z694 u13 13) u16 16),Z4350,(R Z7825 u44 44),(R (R Z694 u13 13) u16 16)⟩,⟨(R u93 Z1484 93),Z5175,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2359 109),Z5736,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3063 64),(R (R Z7009 u40 40) u44 44),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u84 Z1033 84),(R Z4483 u103 103),(R u84 Z1033 84),(R u84 Z1033 84)⟩,⟨Z1723,(R Z5486 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2553 113),(R Z5835 u103 103),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3394,Z7165,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3658,(R Z7532 u44 44),(R u65 Z129 65)⟩,⟨(R u8 Z1215 8),(R Z4638 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R (R Z2082 u72 72) u100 100),Z5592,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨Z2784,(R Z6574 u44 44),Z2784,Z2784⟩⟩,⟨⟨(R u65 Z447 65),Z3877,(R Z7716 u44 44),(R u65 Z447 65)⟩,⟨Z1395,Z5115,Z1395,Z1395⟩,⟨Z2239,(R Z5672 u103 103),Z2239,Z2239⟩,⟨Z2978,Z6875,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),Z4379,(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z828 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1506 29),Z5427,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R (R Z5762 u100 100) u103 103),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨(R Z3100 u128 128),Z7057,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4515 u100 100),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1773,Z5510,Z1773,Z1773⟩,⟨(R u49 Z2590 49),Z5869,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3458,(R Z7240 u40 40),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3528,(R Z7313 u44 44),(R u65 Z29 65)⟩,⟨Z1140,Z4544,Z1140,Z1140⟩,⟨(R u45 Z1885 45),(R Z5532 u100 100),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u84 Z2661 84),Z6126,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R u8 Z261 8),Z3721,(R Z7590 u44 44),(R u8 Z261 8)⟩,⟨(R u93 Z1286 93),Z4683,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2164,(R Z5615 u100 100),Z2164,Z2164⟩,⟨Z2847,Z6755,Z2847,Z2847⟩⟩,⟨⟨(R u12 Z515 12),Z4154,(R Z7770 u40 40),(R u12 Z515 12)⟩,⟨Z1420,(R Z5140 u103 103),Z1420,Z1420⟩,⟨(R u45 Z2306 45),Z5698,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3009,Z6948,Z3009,Z3009⟩⟩,⟨⟨Z954,Z4412,Z954,Z954⟩,⟨(R u29 Z1564 29),Z5451,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2507 113),(R Z5794 u103 103),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7113,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R Z7363 u44 44),(R u65 Z62 65)⟩,⟨Z1169,(R Z4576 u100 100),Z1169,Z1169⟩,⟨Z1961,Z5552,Z1961,Z1961⟩,⟨Z2748,Z6254,Z2748,Z2748⟩⟩,⟨⟨Z298,Z3793,(R Z7644 u40 40),Z298⟩,⟨Z1335,Z4714,Z1335,Z1335⟩,⟨Z2186,Z5635,Z2186,Z2186⟩,⟨Z2885,(R Z6810 u40 40),Z2885,Z2885⟩⟩,⟨⟨(R u12 Z579 12),Z4318,(R Z7803 u40 40),(R u12 Z579 12)⟩,⟨(R u84 Z1457 84),Z5159,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u45 Z2331 45),Z5721,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u127 Z3038 127),Z6979,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨(R u84 Z1021 84),Z4454,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),(R Z5471 u100 100),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2524 49),(R Z5819 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3319,(R Z7147 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3632,Z7502,(R u1 Z100 1)⟩,⟨Z1196,Z4611,Z1196,Z1196⟩,⟨Z1995,Z5572,Z1995,Z1995⟩,⟨Z2772,Z6458,Z2772,Z2772⟩⟩,⟨⟨(R u8 Z365 8),Z3854,Z7688,(R u8 Z365 8)⟩,⟨Z1362,Z5098,Z1362,Z1362⟩,⟨Z2222,Z5657,Z2222,Z2222⟩,⟨Z2946,(R (R Z6856 u40 40) u44 44),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z711 80),Z4355,Z7846,(R u80 Z711 80)⟩,⟨(R u93 Z1489 93),Z5181,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2363 109),Z5741,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3076 u44 44),(R Z7016 u44 44),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u84 Z1037 84),Z4495,(R u84 Z1037 84),(R u84 Z1037 84)⟩,⟨Z1735,Z5492,Z1735,Z1735⟩,⟨(R u113 Z2557 113),Z5845,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3403,Z7182,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z146 8) 12),Z3674,(R Z7540 u40 40),(R u12 (R u8 Z146 8) 12)⟩,⟨(R Z1223 u20 20),(R Z4643 u103 103),(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u109 Z2110 109),Z5596,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2797,(R Z6610 u40 40),Z2797,Z2797⟩⟩,⟨⟨(R u12 Z471 12),Z3887,Z7735,(R u12 Z471 12)⟩,⟨Z1402,(R Z5119 u103 103),Z1402,Z1402⟩,⟨Z2271,Z5676,Z2271,Z2271⟩,⟨Z2984,Z6887,Z2984,Z2984⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4390 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1510 29),(R Z5433 u100 100),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u80 Z2468 80),(R (R Z5766 u100 100) u103 103),(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7063,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1101,Z4520,Z1101,Z1101⟩,⟨Z1811,Z5514,Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z5986,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3464,(R Z7250 u44 44),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3491,(R Z7266 u40 40),(R u1 Z18 1)⟩,⟨Z1114,Z4527,Z1114,Z1114⟩,⟨(R Z1817 u103 103),Z5519,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6054,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3682,(R Z7546 u44 44),(R u1 Z195 1)⟩,⟨(R u84 Z1234 84),Z4656,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨Z2133,Z5603,Z2133,Z2133⟩,⟨(R u127 Z2818 127),Z6682,(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z492,Z4131,(R Z7742 u40 40),Z492⟩,⟨Z1407,Z5124,Z1407,Z1407⟩,⟨(R Z2291 u76 76),(R Z5682 u103 103),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z2989,Z6896,Z2989,Z2989⟩⟩,⟨⟨(R Z905 u20 20),Z4398,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u93 Z1531 93),Z5438,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u80 Z2479 80),(R Z5775 u100 100),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3183,(R Z7088 u44 44),Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3540,(R Z7335 u40 40),Z35⟩,⟨Z1146,(R Z4556 u100 100),Z1146,Z1146⟩,⟨Z1943,Z5538,Z1943,Z1943⟩,⟨(R u84 Z2672 84),(R Z6142 u44 44),(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨Z281,Z3738,(R Z7608 u40 40),Z281⟩,⟨Z1304,Z4695,Z1304,Z1304⟩,⟨Z2174,Z5621,Z2174,Z2174⟩,⟨(R u64 Z2858 64),Z6769,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u15 Z525 15),Z4167,(R Z7776 u44 44),(R u15 Z525 15)⟩,⟨(R u12 Z1432 12),Z5146,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2315 109),Z5705,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3023,Z6959,Z3023,Z3023⟩⟩,⟨⟨(R u84 Z968 84),Z4426,(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u127 (R u93 Z1583 93) 127),Z5458,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u113 Z2512 113),Z5803,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u64 Z3278 64),(R Z7121 u44 44),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3591,(R Z7372 u40 40),(R u65 Z67 65)⟩,⟨Z1177,(R Z4590 u103 103),Z1177,Z1177⟩,⟨Z1968,Z5557,Z1968,Z1968⟩,⟨Z2756,Z6282,Z2756,Z2756⟩⟩,⟨⟨(R u8 Z310 8),Z3810,(R Z7661 u40 40),(R u8 Z310 8)⟩,⟨Z1348,Z4724,Z1348,Z1348⟩,⟨(R Z2210 u44 44),Z5641,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2892 u128 128),Z6824,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R Z4330 u100 100),(R Z7810 u40 40),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1472 29),(R Z5165 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2336 45),(R Z5727 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3052,(R Z6993 u40 40),Z3052,Z3052⟩⟩,⟨⟨(R u84 Z1026 84),Z4462,(R u84 Z1026 84),(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5477,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),(R Z5825 u103 103),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3335,(R Z7153 u44 44),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7507,(R u65 Z116 65)⟩,⟨Z1201,(R Z4627 u103 103),Z1201,Z1201⟩,⟨(R Z2002 u40 40),Z5578,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2777,Z6494,Z2777,Z2777⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3861,(R (R Z7705 u40 40) u44 44),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨Z1381,Z5106,Z1381,Z1381⟩,⟨Z2230,(R Z5663 u100 100),Z2230,Z2230⟩,⟨Z2961,(R Z6861 u40 40),Z2961,Z2961⟩⟩,⟨⟨(R (R u15 (R Z747 u13 13) 15) u16 16),Z4362,(R (R u15 (R Z747 u13 13) 15) u16 16),(R (R u15 (R Z747 u13 13) 15) u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5419,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2384 45),Z5748,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3087,Z7029,Z3087,Z3087⟩⟩,⟨⟨Z1042,Z4502,Z1042,Z1042⟩,⟨(R Z1759 u100 100),Z5499,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u49 Z2577 49),Z5855,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3437,(R Z7219 u40 40),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7272 u44 44),(R u65 Z22 65)⟩,⟨Z1124,Z4535,Z1124,Z1124⟩,⟨Z1834,(R Z5524 u103 103),Z1834,Z1834⟩,⟨Z2628,Z6078,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),Z3708,(R Z7570 u40 40),(R u65 Z227 65)⟩,⟨Z1242,Z4667,Z1242,Z1242⟩,⟨Z2156,(R Z5608 u100 100),Z2156,Z2156⟩,⟨(R u127 Z2831 127),Z6726,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z505,Z4143,(R Z7746 u40 40),Z505⟩,⟨Z1411,(R Z5130 u103 103),Z1411,Z1411⟩,⟨(R u45 Z2297 45),Z5689,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z2993,Z6906,Z2993,Z2993⟩⟩,⟨⟨(R u84 Z920 84),Z4403,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R u93 Z1535 93),Z5443,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2493 49),(R Z5781 u100 100),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7102,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3547,Z7341,(R u1 Z39 1)⟩,⟨Z1151,(R Z4563 u100 100),Z1151,Z1151⟩,⟨Z1949,(R (R Z5543 u100 100) u103 103),Z1949,Z1949⟩,⟨(R u113 Z2708 113),Z6179,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z291,Z3759,(R Z7615 u44 44),Z291⟩,⟨Z1322,Z4700,Z1322,Z1322⟩,⟨Z2178,(R Z5626 u103 103),Z2178,Z2178⟩,⟨Z2870,Z6793,Z2870,Z2870⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4175,Z7784,(R (R Z561 u76 76) u79 79)⟩,⟨Z1443,(R Z5151 u100 100),Z1443,Z1443⟩,⟨(R u109 Z2321 109),(R Z5711 u100 100),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u127 Z3030 127),Z6971,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩,⟨⟨Z979,(R Z4438 u103 103),Z979,Z979⟩,⟨Z1606,(R Z5464 u100 100),Z1606,Z1606⟩,⟨(R u113 Z2516 113),Z5808,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u64 Z3282 64),(R Z7129 u40 40),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3614,(R Z7378 u44 44),(R u65 Z71 65)⟩,⟨Z1184,Z4599,Z1184,Z1184⟩,⟨Z1973,(R Z5562 u103 103),Z1973,Z1973⟩,⟨Z2762,(R Z6370 u40 40),Z2762,Z2762⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3823,(R Z7665 u40 40),(R (R Z349 u72 72) u103 103)⟩,⟨Z1354,Z5091,Z1354,Z1354⟩,⟨(R Z2214 u44 44),Z5647,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u113 Z2921 113),(R Z6840 u40 40),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z671,Z4336,(R Z7820 u44 44),Z671⟩,⟨(R u29 Z1477 29),(R Z5170 u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2356 109),Z5733,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3057 64),(R Z7002 u44 44),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u84 Z1030 84),(R Z4476 u100 100),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5483 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2550 113),(R Z5830 u103 103),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R Z7523 u40 40),(R u65 Z126 65)⟩,⟨(R u8 Z1209 8),(R Z4634 u103 103),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R (R (R Z2079 u72 72) u100 100) u103 103),Z5584,(R (R (R Z2079 u72 72) u100 100) u103 103),(R (R (R Z2079 u72 72) u100 100) u103 103)⟩,⟨Z2781,(R Z6542 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z440 65),Z3874,(R Z7709 u40 40),(R u65 Z440 65)⟩,⟨Z1392,Z5111,Z1392,Z1392⟩,⟨Z2236,(R Z5668 u100 100),Z2236,Z2236⟩,⟨Z2973,(R Z6866 u44 44),Z2973,Z2973⟩⟩,⟨⟨(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),Z4374,(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z824 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1503 29),(R Z5423 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u15 Z2397 15) 45),(R Z5758 u100 100),(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,⟨Z3094,Z7054,Z3094,Z3094⟩⟩,⟨⟨(R u93 Z1076 93),Z4507,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1763,Z5504,Z1763,Z1763⟩,⟨(R u49 Z2587 49),Z5863,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3454,(R Z7230 u40 40),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3505,Z7285,(R u65 Z26 65)⟩,⟨Z1135,Z4540,Z1135,Z1135⟩,⟨(R (R Z1844 u40 40) u44 44),Z5528,(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R Z2652 u20 20),Z6114,(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z244,Z3716,(R Z7581 u44 44),Z244⟩,⟨(R u29 Z1255 29),Z4678,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2160 u44 44),(R Z5612 u100 100),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z2842 64),Z6745,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4150 u100 100),(R Z7752 u44 44),(R Z509 u76 76)⟩,⟨(R u12 Z1416 12),Z5136,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u45 Z2302 45),Z5694,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2997,(R Z6925 u44 44),Z2997,Z2997⟩⟩,⟨⟨Z927,Z4408,Z927,Z927⟩,⟨(R u29 Z1554 29),Z5448,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2502 49),(R Z5790 u103 103),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7110 u40 40),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3569,(R Z7354 u40 40),(R u1 Z43 1)⟩,⟨Z1160,(R Z4568 u100 100),Z1160,Z1160⟩,⟨Z1956,(R Z5548 u100 100),Z1956,Z1956⟩,⟨(R u113 Z2720 113),(R Z6202 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3765,(R Z7636 u44 44),(R Z295 u72 72)⟩,⟨Z1329,Z4710,Z1329,Z1329⟩,⟨Z2183,(R Z5630 u103 103),Z2183,Z2183⟩,⟨Z2878,(R Z6799 u44 44),Z2878,Z2878⟩⟩,⟨⟨(R u12 Z567 12),Z4182,(R (R Z7799 u40 40) u44 44),(R u12 Z567 12)⟩,⟨(R u84 Z1450 84),(R Z5155 u100 100),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5715 u100 100),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3034,(R Z6975 u44 44),Z3034,Z3034⟩⟩,⟨⟨(R u84 Z1018 84),Z4447,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),(R Z5468 u100 100),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2521 113),Z5814,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 (R Z3288 u63 63) 64),(R Z7138 u44 44),(R u64 (R Z3288 u63 63) 64),(R u64 (R Z3288 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3618,Z7489,(R u1 Z91 1)⟩,⟨Z1191,Z4606,Z1191,Z1191⟩,⟨Z1989,Z5568,Z1989,Z1989⟩,⟨Z2769,(R Z6418 u40 40),Z2769,Z2769⟩⟩,⟨⟨(R u8 Z354 8),Z3832,(R Z7670 u44 44),(R u8 Z354 8)⟩,⟨Z1358,Z5095,Z1358,Z1358⟩,⟨Z2219,Z5654,Z2219,Z2219⟩,⟨(R u113 Z2934 113),Z6850,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z4351,(R Z7830 u44 44),(R (R Z695 u13 13) u16 16)⟩,⟨(R u93 Z1485 93),Z5176,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2360 109),Z5738,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3065 64),(R Z7010 u40 40),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u84 Z1034 84),Z4487,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨Z1726,Z5488,Z1726,Z1726⟩,⟨(R u113 Z2554 113),Z5839,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3395,Z7177,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3660,Z7533,(R u65 Z130 65)⟩,⟨Z1216,(R Z4639 u103 103),Z1216,Z1216⟩,⟨Z2083,Z5593,Z2083,Z2083⟩,⟨Z2785,Z6586,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z452 65),Z3878,Z7725,(R u65 Z452 65)⟩,⟨Z1396,Z5116,Z1396,Z1396⟩,⟨Z2240,Z5673,Z2240,Z2240⟩,⟨Z2979,Z6876,Z2979,Z2979⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4380,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),Z5428,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2435,(R (R Z5763 u100 100) u103 103),Z2435,Z2435⟩,⟨(R Z3101 u128 128),Z7059,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1091,(R Z4516 u100 100),Z1091,Z1091⟩,⟨Z1788,(R Z5511 u100 100),Z1788,Z1788⟩,⟨(R u49 Z2591 49),Z5883,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3460,(R Z7241 u44 44),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3531,Z7317,(R u65 Z30 65)⟩,⟨Z1142,Z4546,Z1142,Z1142⟩,⟨(R u109 Z1905 109),(R Z5534 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u84 Z2663 84),Z6127,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R u8 Z262 8),Z3724,(R Z7597 u40 40),(R u8 Z262 8)⟩,⟨(R u93 Z1287 93),Z4686,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2165,(R Z5617 u103 103),Z2165,Z2165⟩,⟨(R u64 Z2849 64),(R Z6756 u40 40),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u12 Z516 12),Z4155,(R Z7771 u40 40),(R u12 Z516 12)⟩,⟨(R u12 Z1423 12),Z5141,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2309 45),Z5699,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3015,(R Z6951 u40 40),Z3015,Z3015⟩⟩,⟨⟨(R Z959 u20 20),Z4414,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 (R u15 Z1565 15) 29),Z5452,(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨(R u113 Z2508 113),Z5796,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7114,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,Z7365,(R u65 Z63 65)⟩,⟨Z1171,(R Z4579 u100 100),Z1171,Z1171⟩,⟨Z1962,Z5553,Z1962,Z1962⟩,⟨Z2749,(R Z6262 u40 40),Z2749,Z2749⟩⟩,⟨⟨(R Z299 u72 72),Z3794,(R Z7645 u44 44),(R Z299 u72 72)⟩,⟨Z1337,Z4715,Z1337,Z1337⟩,⟨Z2187,Z5636,Z2187,Z2187⟩,⟨(R Z2887 u128 128),(R Z6811 u44 44),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4322,(R Z7805 u40 40),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1462 u76 76),Z5160,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u45 Z2332 45),Z5722,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u127 Z3042 127),(R Z6984 u40 40),(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨(R u84 Z1022 84),Z4455,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1654 u128 128),(R Z5473 u103 103),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u49 Z2525 49),(R Z5820 u103 103),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3320,(R Z7148 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3633,Z7503,(R u1 Z101 1)⟩,⟨Z1197,Z4615,Z1197,Z1197⟩,⟨Z1996,Z5573,Z1996,Z1996⟩,⟨Z2773,(R Z6462 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3855,(R Z7689 u40 40),(R (R u8 Z374 8) u16 16)⟩,⟨Z1368,Z5099,Z1368,Z1368⟩,⟨Z2223,Z5658,Z2223,Z2223⟩,⟨Z2949,(R Z6857 u40 40),Z2949,Z2949⟩⟩,⟨⟨(R u80 Z712 80),Z4356,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1490 93),Z5187,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2364 109),Z5743,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3080,(R Z7017 u44 44),Z3080,Z3080⟩⟩,⟨⟨(R u84 Z1038 84),Z4496,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1736,Z5494,Z1736,Z1736⟩,⟨(R u113 Z2558 113),Z5847,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z7185,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z152 8) 12),Z3675,(R Z7541 u40 40),(R u12 (R u8 Z152 8) 12)⟩,⟨(R u84 Z1228 84),(R Z4644 u103 103),(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨(R u109 Z2115 109),(R Z5598 u100 100),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R Z2809 u63 63),(R Z6614 u40 40),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u12 Z472 12),Z3889,Z7736,(R u12 Z472 12)⟩,⟨Z1403,Z5120,Z1403,Z1403⟩,⟨Z2274,Z5677,Z2274,Z2274⟩,⟨Z2985,Z6891,Z2985,Z2985⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4391 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1527 93),Z5434,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u80 Z2470 80),(R Z5768 u100 100),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7065,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1107,(R Z4522 u103 103),Z1107,Z1107⟩,⟨(R (R Z1812 u100 100) u103 103),Z5515,(R (R Z1812 u100 100) u103 103),(R (R Z1812 u100 100) u103 103)⟩,⟨(R u113 Z2605 113),(R Z5998 u40 40),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3465,Z7254,Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3493,(R Z7267 u40 40),(R u65 Z19 65)⟩,⟨Z1116,Z4530,Z1116,Z1116⟩,⟨Z1821,Z5521,Z1821,Z1821⟩,⟨(R u113 Z2616 113),Z6062,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3684,(R Z7547 u44 44),(R u1 Z201 1)⟩,⟨Z1236,Z4658,Z1236,Z1236⟩,⟨Z2136,Z5604,Z2136,Z2136⟩,⟨Z2820,Z6683,Z2820,Z2820⟩⟩,⟨⟨Z495,Z4135,(R Z7743 u40 40),Z495⟩,⟨Z1408,Z5125,Z1408,Z1408⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z5683 u103 103),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z2990,Z6898,Z2990,Z2990⟩⟩,⟨⟨(R Z906 u20 20),Z4399,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1532 93),Z5439,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2482 u128 128),(R Z5776 u100 100),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7096,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3542,(R Z7336 u44 44),(R u1 Z36 1)⟩,⟨Z1147,(R (R Z4559 u100 100) u103 103),Z1147,Z1147⟩,⟨(R Z1945 u40 40),Z5539,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2675 u100 100),Z6146,(R Z2675 u100 100),(R Z2675 u100 100)⟩⟩,⟨⟨Z282,Z3741,(R Z7609 u40 40),Z282⟩,⟨Z1307,Z4696,Z1307,Z1307⟩,⟨Z2175,Z5622,Z2175,Z2175⟩,⟨(R Z2863 u40 40),Z6770,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R u15 Z531 15),Z4171,(R Z7777 u44 44),(R u15 Z531 15)⟩,⟨(R Z1435 u20 20),(R Z5148 u100 100),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨(R u109 Z2317 109),(R Z5708 u100 100),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u127 Z3026 127),Z6962,(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩,⟨⟨(R u84 Z969 84),(R Z4430 u100 100),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u93 Z1590 93),Z5459,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2513 113),Z5804,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u64 Z3279 64),Z7125,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3594,(R Z7374 u40 40),(R u65 Z68 65)⟩,⟨Z1180,(R Z4591 u103 103),Z1180,Z1180⟩,⟨Z1969,(R Z5559 u103 103),Z1969,Z1969⟩,⟨Z2757,Z6354,Z2757,Z2757⟩⟩,⟨⟨(R u15 Z320 15),Z3811,(R Z7662 u40 40),(R u15 Z320 15)⟩,⟨Z1349,Z5088,Z1349,Z1349⟩,⟨(R Z2211 u44 44),Z5643,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2893,Z6826,Z2893,Z2893⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4331 u100 100),(R Z7815 u40 40),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5166 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2337 45),(R Z5728 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3053 64),(R Z6994 u44 44),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R u84 Z1027 84),Z4464,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5478,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),(R Z5826 u103 103),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3337,(R Z7154 u44 44),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z7509,(R u65 Z117 65)⟩,⟨Z1203,(R Z4630 u103 103),Z1203,Z1203⟩,⟨Z2003,Z5579,Z2003,Z2003⟩,⟨Z2778,(R Z6506 u44 44),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z408 1),Z3866,(R Z7706 u40 40),(R u1 Z408 1)⟩,⟨Z1383,(R Z5107 u103 103),Z1383,Z1383⟩,⟨Z2231,(R (R Z5664 u100 100) u103 103),Z2231,Z2231⟩,⟨Z2962,(R Z6863 u44 44),Z2962,Z2962⟩⟩,⟨⟨(R (R u15 (R Z748 u13 13) 15) u16 16),Z4364,(R (R u15 (R Z748 u13 13) 15) u16 16),(R (R u15 (R Z748 u13 13) 15) u16 16)⟩,⟨Z1500,Z5420,Z1500,Z1500⟩,⟨(R u45 (R u15 Z2386 15) 45),Z5750,(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,⟨Z3088,Z7037,Z3088,Z3088⟩⟩,⟨⟨(R u29 Z1044 29),Z4503,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1760 u100 100),Z5500,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u49 Z2578 49),Z5857,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3439,(R Z7220 u44 44),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7273 u44 44),(R u65 Z23 65)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨(R (R Z1839 u40 40) u44 44),Z5525,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨Z2645,Z6102,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3710,(R Z7571 u44 44),(R u65 Z232 65)⟩,⟨(R u84 Z1245 84),Z4668,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R Z2157 u44 44),(R (R Z5609 u100 100) u103 103),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R Z2836 u103 103),Z6736,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R Z506 u76 76),Z4146,(R Z7748 u44 44),(R Z506 u76 76)⟩,⟨Z1412,Z5132,Z1412,Z1412⟩,⟨(R u45 Z2298 45),Z5690,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2994,(R Z6909 u40 40),Z2994,Z2994⟩⟩,⟨⟨(R u84 Z921 84),Z4404,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u93 Z1536 93),(R Z5444 u100 100),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2495 49),(R Z5783 u100 100),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3209 u125 125),Z7107,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3563,(R Z7345 u40 40),(R u1 Z40 1)⟩,⟨Z1154,(R Z4564 u100 100),Z1154,Z1154⟩,⟨Z1951,(R Z5544 u100 100),Z1951,Z1951⟩,⟨(R u113 Z2713 113),Z6186,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z3760,(R Z7616 u44 44),Z292⟩,⟨Z1323,Z4702,Z1323,Z1323⟩,⟨Z2179,(R Z5627 u103 103),Z2179,Z2179⟩,⟨Z2872,Z6794,Z2872,Z2872⟩⟩,⟨⟨(R Z562 u76 76),Z4176,Z7789,(R Z562 u76 76)⟩,⟨(R u84 Z1444 84),(R Z5152 u100 100),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u109 Z2322 109),(R Z5712 u100 100),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u127 Z3031 127),Z6972,(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩,⟨⟨Z988,(R Z4439 u103 103),Z988,Z988⟩,⟨(R u64 Z1624 64),(R (R Z5465 u100 100) u103 103),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2517 113),Z5809,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u64 Z3283 64),(R Z7130 u44 44),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z88,Z3615,(R Z7380 u44 44),Z88⟩,⟨Z1186,Z4602,Z1186,Z1186⟩,⟨Z1974,(R Z5563 u103 103),Z1974,Z1974⟩,⟨Z2763,(R Z6371 u40 40),Z2763,Z2763⟩⟩,⟨⟨(R (R (R Z350 u72 72) u79 79) u103 103),Z3825,(R Z7667 u44 44),(R (R (R Z350 u72 72) u79 79) u103 103)⟩,⟨Z1355,(R Z5092 u100 100),Z1355,Z1355⟩,⟨Z2215,Z5648,Z2215,Z2215⟩,⟨(R u113 Z2927 113),(R Z6841 u44 44),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z692 u13 13) u16 16),Z4342,(R Z7821 u44 44),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1479 29),Z5173,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2357 109),Z5734,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3059 64),Z7003,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u84 Z1031 84),Z4479,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5484 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2551 113),(R Z5832 u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3392,Z7159,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3654,(R Z7524 u44 44),(R u65 Z127 65)⟩,⟨Z1210,(R Z4635 u103 103),Z1210,Z1210⟩,⟨(R (R Z2080 u72 72) u103 103),Z5587,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2782,Z6554,Z2782,Z2782⟩⟩,⟨⟨(R u65 Z441 65),Z3875,(R Z7710 u40 40),(R u65 Z441 65)⟩,⟨Z1393,Z5112,Z1393,Z1393⟩,⟨Z2237,(R Z5669 u100 100),Z2237,Z2237⟩,⟨Z2975,(R Z6867 u44 44),Z2975,Z2975⟩⟩,⟨⟨(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),Z4376,(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80),(R u80 (R (R (R Z825 u72 72) u76 76) u79 79) 80)⟩,⟨(R u29 Z1504 29),Z5425,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2409 109),(R Z5759 u100 100),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3098,Z7055,Z3098,Z3098⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4513 u100 100),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1765,Z5506,Z1765,Z1765⟩,⟨(R u49 Z2588 49),Z5864,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3455,(R Z7231 u44 44),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3506,Z7308,(R u65 Z27 65)⟩,⟨Z1137,Z4542,Z1137,Z1137⟩,⟨Z1871,Z5529,Z1871,Z1871⟩,⟨(R Z2653 u20 20),Z6118,(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z247,Z3718,Z7588,Z247⟩,⟨(R u29 Z1267 29),Z4679,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2161,(R Z5613 u100 100),Z2161,Z2161⟩,⟨Z2844,Z6750,Z2844,Z2844⟩⟩,⟨⟨(R Z511 u76 76),(R Z4151 u100 100),Z7761,(R Z511 u76 76)⟩,⟨Z1417,(R Z5138 u100 100),Z1417,Z1417⟩,⟨(R u45 Z2303 45),Z5695,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2998,Z6946,Z2998,Z2998⟩⟩,⟨⟨Z934,Z4410,Z934,Z934⟩,⟨(R u29 Z1555 29),Z5449,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2505 49),(R Z5792 u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7111 u44 44),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3570,(R Z7355 u44 44),(R u1 Z44 1)⟩,⟨Z1161,(R Z4572 u100 100),Z1161,Z1161⟩,⟨Z1957,(R Z5549 u100 100),Z1957,Z1957⟩,⟨(R Z2731 u125 125),(R Z6206 u44 44),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z296 u72 72),Z3767,Z7638,(R Z296 u72 72)⟩,⟨Z1330,Z4711,Z1330,Z1330⟩,⟨Z2184,Z5633,Z2184,Z2184⟩,⟨Z2879,Z6802,Z2879,Z2879⟩⟩,⟨⟨(R u12 Z568 12),Z4183,(R (R Z7800 u40 40) u44 44),(R u12 Z568 12)⟩,⟨Z1452,(R Z5157 u103 103),Z1452,Z1452⟩,⟨Z2329,(R Z5717 u103 103),Z2329,Z2329⟩,⟨Z3035,Z6976,Z3035,Z3035⟩⟩,⟨⟨(R u84 Z1019 84),Z4451,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u80 Z1644 80),(R Z5469 u100 100),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2522,(R Z5817 u103 103),Z2522,Z2522⟩,⟨(R u64 (R Z3289 u63 63) 64),(R (R Z7145 u40 40) u44 44),(R u64 (R Z3289 u63 63) 64),(R u64 (R Z3289 u63 63) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3619,(R Z7493 u40 40),(R u1 Z92 1)⟩,⟨Z1193,Z4607,Z1193,Z1193⟩,⟨Z1990,Z5569,Z1990,Z1990⟩,⟨Z2770,Z6450,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z356 8),Z3839,(R Z7671 u44 44),(R u8 Z356 8)⟩,⟨Z1359,Z5096,Z1359,Z1359⟩,⟨Z2220,(R Z5655 u103 103),Z2220,Z2220⟩,⟨(R u113 Z2939 113),Z6851,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R Z696 u13 13),Z4352,Z7835,(R Z696 u13 13)⟩,⟨(R u93 Z1486 93),Z5179,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2361 109),Z5739,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3067,(R Z7011 u40 40),Z3067,Z3067⟩⟩,⟨⟨(R u84 Z1035 84),Z4490,(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1733,Z5490,Z1733,Z1733⟩,⟨(R u113 Z2555 113),Z5843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3397,(R Z7180 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3671,Z7536,Z139⟩,⟨(R u8 Z1217 8),(R Z4640 u103 103),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u45 Z2084 45),Z5594,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2786,(R (R Z6602 u40 40) u44 44),Z2786,Z2786⟩⟩,⟨⟨Z459,Z3879,(R Z7733 u40 40),Z459⟩,⟨Z1400,(R Z5117 u100 100),Z1400,Z1400⟩,⟨Z2241,Z5674,Z2241,Z2241⟩,⟨Z2982,Z6878,Z2982,Z2982⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4384 u100 100),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1508 29),Z5429,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R Z5764 u100 100) u103 103),(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨(R Z3103 u128 128),(R Z7060 u40 40),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1095,Z4518,Z1095,Z1095⟩,⟨Z1789,Z5512,Z1789,Z1789⟩,⟨(R u113 Z2602 113),Z5907,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3462,Z7245,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3533,(R Z7324 u40 40),(R u65 Z31 65)⟩,⟨Z1143,Z4547,Z1143,Z1143⟩,⟨(R u109 Z1906 109),Z5535,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2665,Z6130,Z2665,Z2665⟩⟩,⟨⟨(R u8 Z263 8),Z3733,(R Z7598 u44 44),(R u8 Z263 8)⟩,⟨(R u93 Z1292 93),Z4687,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2170,Z5618,Z2170,Z2170⟩,⟨(R u64 Z2851 64),(R Z6757 u44 44),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R Z4159 u103 103),(R Z7772 u40 40),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u12 Z1425 12),Z5142,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z5700,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z3019,(R Z6952 u44 44),Z3019,Z3019⟩⟩,⟨⟨(R Z960 u20 20),Z4415,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z5454 u100 100),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R u113 Z2509 113),Z5797,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u64 Z3275 64),Z7115,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3581,Z7367,(R u65 Z64 65)⟩,⟨Z1172,(R Z4580 u100 100),Z1172,Z1172⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨Z2750,(R Z6266 u44 44),Z2750,Z2750⟩⟩,⟨⟨Z300,Z3795,(R Z7652 u40 40),Z300⟩,⟨Z1341,Z4716,Z1341,Z1341⟩,⟨Z2188,Z5638,Z2188,Z2188⟩,⟨(R Z2888 u128 128),Z6815,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4326,(R Z7806 u40 40),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1468 29),Z5161,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2333 45),Z5723,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u127 Z3043 127),(R Z6985 u44 44),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨(R u84 Z1023 84),Z4456,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1659,Z5474,Z1659,Z1659⟩,⟨(R u49 Z2526 49),(R Z5821 u103 103),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3325,(R Z7149 u40 40),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3639,(R Z7504 u40 40),(R u1 Z102 1)⟩,⟨Z1198,Z4616,Z1198,Z1198⟩,⟨(R Z1998 u40 40),Z5574,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2774,(R Z6466 u44 44),Z2774,Z2774⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3856,(R Z7690 u44 44),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨Z1369,Z5100,Z1369,Z1369⟩,⟨Z2224,Z5659,Z2224,Z2224⟩,⟨Z2950,(R Z6858 u40 40),Z2950,Z2950⟩⟩,⟨⟨Z722,Z4358,Z722,Z722⟩,⟨(R u93 Z1491 93),Z5188,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2365 109),Z5744,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3081,(R Z7019 u44 44),Z3081,Z3081⟩⟩,⟨⟨(R u84 Z1039 84),Z4498,(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1737,Z5495,Z1737,Z1737⟩,⟨Z2574,Z5848,Z2574,Z2574⟩,⟨Z3432,Z7203,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),Z3677,(R Z7542 u40 40),(R u12 (R u8 Z159 8) 12)⟩,⟨Z1229,Z4650,Z1229,Z1229⟩,⟨(R u109 Z2121 109),(R Z5600 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2810,(R Z6630 u44 44),Z2810,Z2810⟩⟩,⟨⟨(R u12 Z475 12),Z3892,Z7738,(R u12 Z475 12)⟩,⟨Z1404,Z5121,Z1404,Z1404⟩,⟨Z2280,Z5678,Z2280,Z2280⟩,⟨Z2986,Z6892,Z2986,Z2986⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4392 u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1528 93),(R Z5435 u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2472,(R Z5770 u100 100),Z2472,Z2472⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7066,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z1108,(R Z4523 u103 103),Z1108,Z1108⟩,⟨(R (R Z1813 u100 100) u103 103),Z5516,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u113 Z2612 113),(R Z6002 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3467,(R Z7257 u40 40),Z3467,Z3467⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3495,(R Z7269 u40 40),(R u65 Z20 65)⟩,⟨Z1117,Z4531,Z1117,Z1117⟩,⟨Z1822,(R Z5522 u100 100),Z1822,Z1822⟩,⟨(R u113 Z2617 113),(R Z6070 u40 40),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3688,(R Z7550 u44 44),(R u65 Z221 65)⟩,⟨(R u84 Z1238 84),Z4659,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨Z2145,Z5605,Z2145,Z2145⟩,⟨(R u127 Z2822 127),(R Z6723 u40 40),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z503,Z4138,(R Z7744 u40 40),Z503⟩,⟨Z1409,(R Z5128 u100 100),Z1409,Z1409⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z5684 u103 103),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z2991,Z6903,Z2991,Z2991⟩⟩,⟨⟨(R Z907 u20 20),Z4401,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1533 93),Z5440,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2491 49),(R Z5777 u100 100),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7099 u40 40),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3543,Z7338,(R u1 Z37 1)⟩,⟨Z1148,(R (R Z4560 u100 100) u103 103),Z1148,Z1148⟩,⟨(R Z1946 u40 40),Z5540,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2681,Z6154,Z2681,Z2681⟩⟩,⟨⟨Z283,Z3756,(R Z7610 u40 40),Z283⟩,⟨Z1316,Z4698,Z1316,Z1316⟩,⟨Z2176,Z5623,Z2176,Z2176⟩,⟨Z2867,(R Z6771 u40 40),Z2867,Z2867⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),Z4172,(R Z7779 u44 44),(R (R Z559 u76 76) u79 79)⟩,⟨Z1440,(R (R Z5149 u100 100) u103 103),Z1440,Z1440⟩,⟨(R u109 Z2318 109),(R (R Z5709 u100 100) u103 103),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R Z6964 u44 44),Z3028,Z3028⟩⟩,⟨⟨(R u84 Z970 84),(R Z4432 u100 100),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5460,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u113 Z2514 113),Z5805,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u64 Z3280 64),Z7126,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3595,(R Z7375 u40 40),(R u65 Z69 65)⟩,⟨Z1181,Z4594,Z1181,Z1181⟩,⟨Z1971,(R Z5560 u103 103),Z1971,Z1971⟩,⟨Z2758,Z6362,Z2758,Z2758⟩⟩,⟨⟨(R (R Z347 u72 72) u79 79),Z3813,(R Z7663 u40 40),(R (R Z347 u72 72) u79 79)⟩,⟨Z1350,Z5089,Z1350,Z1350⟩,⟨(R Z2212 u44 44),Z5644,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6831 u40 40),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4332 u100 100),(R Z7818 u44 44),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1474 29),(R Z5168 u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2338 45),(R Z5729 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3054,Z6996,Z3054,Z3054⟩⟩,⟨⟨(R u84 Z1028 84),Z4470,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5479,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z5828 u103 103),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3339,(R Z7155 u44 44),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z7510,(R u65 Z118 65)⟩,⟨(R u8 Z1204 8),(R Z4631 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2070,Z5581,Z2070,Z2070⟩,⟨Z2779,Z6534,Z2779,Z2779⟩⟩,⟨⟨(R Z429 u13 13),Z3868,(R Z7707 u40 40),(R Z429 u13 13)⟩,⟨Z1386,Z5109,Z1386,Z1386⟩,⟨Z2232,(R Z5666 u100 100),Z2232,Z2232⟩,⟨Z2965,(R Z6864 u44 44),Z2965,Z2965⟩⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z4370,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨(R u29 Z1501 29),(R Z5421 u100 100),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2393 45),(R (R Z5753 u100 100) u103 103),(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3092,(R Z7045 u40 40),Z3092,Z3092⟩⟩,⟨⟨(R u29 Z1050 29),Z4504,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1761 u100 100),Z5501,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u49 Z2579 49),Z5858,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3451,Z7224,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3501,(R Z7275 u44 44),(R u65 Z24 65)⟩,⟨Z1131,Z4538,Z1131,Z1131⟩,⟨(R (R Z1840 u40 40) u44 44),Z5526,(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R Z2650 u20 20),Z6106,(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,Z7573,(R u65 Z233 65)⟩,⟨(R Z1251 u72 72),Z4675,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2158 u44 44),(R Z5610 u100 100),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z2840,(R Z6740 u40 40),Z2840,Z2840⟩⟩,⟨⟨(R Z507 u76 76),Z4147,(R Z7749 u44 44),(R Z507 u76 76)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨(R u45 Z2299 45),Z5691,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2995,(R Z6910 u44 44),Z2995,Z2995⟩⟩,⟨⟨(R u84 Z922 84),Z4406,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1552,Z5445,Z1552,Z1552⟩,⟨(R u49 Z2497 49),(R Z5784 u100 100),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u127 Z3254 127),Z7108,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3564,(R Z7346 u44 44),(R u1 Z41 1)⟩,⟨Z1155,(R Z4566 u100 100),Z1155,Z1155⟩,⟨Z1953,(R Z5546 u100 100),Z1953,Z1953⟩,⟨(R u113 Z2714 113),Z6187,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z293,Z3761,Z7625,Z293⟩,⟨Z1327,Z4703,Z1327,Z1327⟩,⟨Z2180,(R Z5628 u103 103),Z2180,Z2180⟩,⟨Z2873,Z6797,Z2873,Z2873⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4178,(R (R Z7797 u40 40) u44 44),(R (R Z563 u76 76) u79 79)⟩,⟨Z1446,(R Z5153 u100 100),Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R Z5713 u100 100),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u127 Z3032 127),Z6973,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩,⟨⟨(R u84 Z1016 84),Z4442,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),(R Z5466 u100 100),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2518 113),Z5811,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u64 Z3284 64),Z7134,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3616,(R Z7381 u44 44),(R u1 Z89 1)⟩,⟨Z1187,Z4603,Z1187,Z1187⟩,⟨Z1975,(R Z5564 u103 103),Z1975,Z1975⟩,⟨Z2764,Z6402,Z2764,Z2764⟩⟩,⟨⟨(R (R (R Z351 u72 72) u79 79) u103 103),Z3829,(R Z7668 u44 44),(R (R (R Z351 u72 72) u79 79) u103 103)⟩,⟨Z1356,Z5093,Z1356,Z1356⟩,⟨Z2217,Z5650,Z2217,Z2217⟩,⟨(R u113 Z2928 113),(R Z6848 u40 40),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z693 u13 13) u16 16),Z4347,(R Z7823 u44 44),(R (R Z693 u13 13) u16 16)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5174,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2358 109),Z5735,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3061,Z7004,Z3061,Z3061⟩⟩,⟨⟨(R u84 Z1032 84),(R Z4482 u103 103),(R u84 Z1032 84),(R u84 Z1032 84)⟩,⟨Z1712,(R Z5485 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2552 113),(R Z5833 u103 103),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3393,Z7163,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3656,(R Z7531 u40 40),(R u65 Z128 65)⟩,⟨(R u8 Z1211 8),(R Z4636 u103 103),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u103 103),(R Z5588 u100 100),(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R (R Z2081 u72 72) u100 100) u103 103)⟩,⟨Z2783,(R Z6570 u40 40),Z2783,Z2783⟩⟩,⟨⟨(R u65 Z446 65),Z3876,(R Z7712 u44 44),(R u65 Z446 65)⟩,⟨Z1394,Z5113,Z1394,Z1394⟩,⟨Z2238,(R Z5670 u100 100),Z2238,Z2238⟩,⟨Z2976,Z6874,Z2976,Z2976⟩⟩,⟨⟨(R u80 (R (R Z826 u76 76) u79 79) 80),Z4378,(R u80 (R (R Z826 u76 76) u79 79) 80),(R u80 (R (R Z826 u76 76) u79 79) 80)⟩,⟨(R u29 Z1505 29),Z5426,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R (R Z5761 u100 100) u103 103),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨(R Z3099 u128 128),Z7056,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4514 u100 100),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1770,Z5509,Z1770,Z1770⟩,⟨(R u49 Z2589 49),Z5866,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3456,Z7235,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3527,(R Z7312 u40 40),(R u65 Z28 65)⟩,⟨Z1139,Z4543,Z1139,Z1139⟩,⟨(R u45 Z1873 45),Z5530,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2659,Z6122,Z2659,Z2659⟩⟩,⟨⟨(R u8 Z250 8),Z3719,(R Z7589 u40 40),(R u8 Z250 8)⟩,⟨(R u93 Z1281 93),Z4680,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2162 u44 44),(R Z5614 u100 100),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u64 Z2845 64),Z6751,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z512,(R Z4152 u100 100),(R (R Z7769 u40 40) u44 44),Z512⟩,⟨(R u12 Z1419 12),Z5139,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2304 45),Z5696,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2999,Z6947,Z2999,Z2999⟩⟩,⟨⟨Z936,Z4411,Z936,Z936⟩,⟨(R u29 (R u15 Z1556 15) 29),Z5450,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,⟨(R u113 Z2506 113),(R Z5793 u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7112,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R Z7362 u40 40),(R u1 Z45 1)⟩,⟨Z1167,(R Z4575 u100 100),Z1167,Z1167⟩,⟨Z1960,(R Z5551 u103 103),Z1960,Z1960⟩,⟨Z2734,Z6247,Z2734,Z2734⟩⟩,⟨⟨(R Z297 u72 72),Z3774,Z7640,(R Z297 u72 72)⟩,⟨Z1333,Z4712,Z1333,Z1333⟩,⟨Z2185,Z5634,Z2185,Z2185⟩,⟨Z2882,Z6803,Z2882,Z2882⟩⟩,⟨⟨(R u12 Z573 12),Z4314,(R (R Z7801 u40 40) u44 44),(R u12 Z573 12)⟩,⟨(R u84 Z1454 84),Z5158,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u45 Z2330 45),Z5719,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u127 Z3037 127),Z6977,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨(R u84 Z1020 84),Z4452,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u80 Z1646 80),(R Z5470 u100 100),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u49 Z2523 49),(R Z5818 u103 103),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3318,(R Z7146 u40 40),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3620,Z7501,(R u1 Z99 1)⟩,⟨Z1195,Z4608,Z1195,Z1195⟩,⟨Z1994,Z5570,Z1994,Z1994⟩,⟨Z2771,Z6454,Z2771,Z2771⟩⟩,⟨⟨(R u8 Z359 8),Z3847,Z7680,(R u8 Z359 8)⟩,⟨Z1360,Z5097,Z1360,Z1360⟩,⟨Z2221,Z5656,Z2221,Z2221⟩,⟨(R Z2942 u125 125),Z6853,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u80 Z708 80),Z4354,Z7844,(R u80 Z708 80)⟩,⟨(R u93 Z1487 93),Z5180,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2362 109),Z5740,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3070 64),(R Z7013 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u84 Z1036 84),Z4491,(R u84 Z1036 84),(R u84 Z1036 84)⟩,⟨Z1734,Z5491,Z1734,Z1734⟩,⟨(R u113 Z2556 113),Z5844,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3399,(R Z7181 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3672,(R (R Z7539 u40 40) u44 44),Z141⟩,⟨(R u8 Z1221 8),(R Z4642 u103 103),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 Z2096 45),Z5595,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2787,(R Z6606 u40 40),Z2787,Z2787⟩⟩,⟨⟨Z466,Z3881,(R Z7734 u44 44),Z466⟩,⟨Z1401,Z5118,Z1401,Z1401⟩,⟨Z2269,Z5675,Z2269,Z2269⟩,⟨Z2983,Z6885,Z2983,Z2983⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4387,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1509 29),Z5431,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2466,(R (R Z5765 u100 100) u103 103),Z2466,Z2466⟩,⟨(R Z3104 u128 128),(R Z7061 u44 44),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1096,Z4519,Z1096,Z1096⟩,⟨Z1791,(R Z5513 u103 103),Z1791,Z1791⟩,⟨(R u113 Z2603 113),Z5954,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3463,(R Z7249 u40 40),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3536,(R Z7325 u44 44),(R u65 Z32 65)⟩,⟨Z1144,Z4548,Z1144,Z1144⟩,⟨(R Z1920 u103 103),Z5536,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u84 Z2667 84),Z6134,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z267,Z3735,(R (R Z7605 u40 40) u44 44),Z267⟩,⟨(R u93 Z1293 93),Z4688,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2171,Z5619,Z2171,Z2171⟩,⟨Z2853,Z6759,Z2853,Z2853⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4162,(R Z7773 u40 40),(R u15 (R u12 Z519 12) 15)⟩,⟨Z1426,Z5144,Z1426,Z1426⟩,⟨(R u109 Z2313 109),Z5702,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3020 u63 63),Z6954,(R Z3020 u63 63),(R Z3020 u63 63)⟩⟩,⟨⟨Z962,Z4422,Z962,Z962⟩,⟨(R u93 Z1580 93),Z5455,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2510 113),Z5798,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u64 Z3276 64),Z7119,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3585,(R (R Z7370 u40 40) u44 44),(R u65 Z65 65)⟩,⟨Z1173,(R Z4583 u100 100),Z1173,Z1173⟩,⟨Z1966,Z5555,Z1966,Z1966⟩,⟨Z2754,(R Z6267 u44 44),Z2754,Z2754⟩⟩,⟨⟨(R u15 (R u8 Z308 8) 15),Z3799,(R Z7653 u44 44),(R u15 (R u8 Z308 8) 15)⟩,⟨Z1343,Z4722,Z1343,Z1343⟩,⟨Z2189,Z5639,Z2189,Z2189⟩,⟨(R Z2890 u128 128),(R Z6821 u40 40),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4328,(R Z7808 u40 40),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1469 29),Z5162,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2334 45),(R Z5725 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u127 Z3044 127),Z6989,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R u84 Z1024 84),Z4459,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5475,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),(R Z5823 u103 103),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3328,(R Z7150 u40 40),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3641,(R Z7505 u44 44),(R u1 Z104 1)⟩,⟨Z1199,(R Z4622 u103 103),Z1199,Z1199⟩,⟨(R Z1999 u40 40),Z5575,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z2775,Z6470,Z2775,Z2775⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3857,(R Z7697 u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨Z1374,Z5103,Z1374,Z1374⟩,⟨Z2225,Z5660,Z2225,Z2225⟩,⟨Z2958,(R Z6859 u40 40),Z2958,Z2958⟩⟩,⟨⟨(R (R u15 (R Z745 u13 13) 15) u16 16),Z4359,(R (R u15 (R Z745 u13 13) 15) u16 16),(R (R u15 (R Z745 u13 13) 15) u16 16)⟩,⟨(R u93 Z1493 93),Z5190,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2382,Z5745,Z2382,Z2382⟩,⟨Z3082,(R Z7020 u44 44),Z3082,Z3082⟩⟩,⟨⟨(R u84 Z1040 84),Z4499,(R u84 Z1040 84),(R u84 Z1040 84)⟩,⟨Z1755,Z5496,Z1755,Z1755⟩,⟨Z2575,Z5853,Z2575,Z2575⟩,⟨Z3433,(R Z7207 u40 40),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z3679,(R Z7543 u40 40),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨Z1231,Z4651,Z1231,Z1231⟩,⟨(R u109 Z2122 109),Z5601,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u127 Z2815 127),(R Z6634 u44 44),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z478,Z3966,Z7739,Z478⟩,⟨Z1405,Z5122,Z1405,Z1405⟩,⟨(R Z2289 u100 100),(R Z5680 u103 103),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z2987,(R Z6893 u40 40),Z2987,Z2987⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4394,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1529 93),Z5436,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u80 Z2474 80),(R Z5772 u100 100),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3158,Z7083,Z3158,Z3158⟩⟩,⟨⟨Z1111,(R Z4524 u103 103),Z1111,Z1111⟩,⟨(R (R Z1814 u100 100) u103 103),Z5517,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u113 Z2613 113),Z6030,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3488,(R Z7258 u44 44),Z3488,Z3488⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38959 ok38959)
