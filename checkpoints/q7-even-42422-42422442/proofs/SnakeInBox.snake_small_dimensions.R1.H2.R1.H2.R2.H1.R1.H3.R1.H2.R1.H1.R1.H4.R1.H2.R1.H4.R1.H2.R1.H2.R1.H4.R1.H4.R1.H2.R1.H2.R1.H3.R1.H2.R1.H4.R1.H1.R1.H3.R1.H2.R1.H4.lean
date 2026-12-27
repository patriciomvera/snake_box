import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s22262 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138549404860488) (lf 155653) (lf 155653)) (node (lf 103915996881045) (lf 9297978763947629002798) (lf 103915996881045) (lf 103915996881045)) (node (lf 1663131) (lf 1071964473856475204) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 2885787659) (lf 9297933719155262193694) (lf 2885787659) (lf 2885787659)) (node (lf 4362592303) (lf 100060793208886) (lf 4362592303) (lf 4362592303)) (node (lf 7315693605) (lf 882780299661443080) (lf 7315693605) (lf 7315693605)) (lf 3244397)) (node (node (lf 12282159251) (lf 1135001672419213352) (lf 12282159251) (lf 12282159251)) (node (lf 5302231115) (lf 9298167931624653324364) (lf 5302231115) (lf 5302231115)) (node (lf 2007157) (lf 936826793724870670) (lf 2007157) (lf 2007157)) (lf 107213926793256)) (node (node (lf 31338833158153) (lf 8264925065921484406828) (lf 31338833158153) (lf 31338833158153)) (node (lf 16309215443) (lf 140747891392526) (lf 16309215443) (lf 16309215443)) (node (lf 17249067261) (lf 936856480538820676) (lf 17249067261) (lf 17249067261)) (lf 878307492533633076))) (node (node (node (lf 1335435) (lf 117658683621454) (lf 1335435) (lf 1335435)) (node (lf 855784546461073558) (lf 7822338317239982850094) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353237) (lf 114359611883600) (lf 16980353237) (lf 16980353237)) (lf 3547567)) (node (node (lf 918828891447050372) (lf 8264952079822667284510) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 17114325167) (lf 963875879145504832) (lf 17114325167) (lf 17114325167)) (node (lf 16040943819) (lf 6051171644292049518604) (lf 16040943819) (lf 16040943819)) (lf 3219847)) (node (node (lf 1269899) (lf 98961281417256) (lf 1269899) (lf 1269899)) (node (lf 100344827885064449117683724) (lf 698140414741495816) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1135041812513849524) (lf 9076536757075279380502) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 123158389325864)) (node (node (lf 103915460010125) (lf 9297978762848117375020) (lf 103915460010125) (lf 103915460010125)) (node (lf 990909030104334484) (lf 1130511268676403222) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3162371) (lf 1153056758496673872) (lf 3162371) (lf 3162371)) (lf 878307492667850806))) (node (node (node (lf 11074084997) (lf 1144030866671910996) (lf 11074084997) (lf 11074084997)) (node (lf 1548459) (lf 9298167915131978907694) (lf 1548459) (lf 1548459)) (node (lf 15101321375) (lf 140754334679156) (lf 15101321375) (lf 15101321375)) (lf 3293515)) (node (node (lf 122893) (lf 918821190503039006) (lf 122893) (lf 122893)) (node (lf 97926681115943860034904130) (lf 8265096213702441074752) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906480301) (lf 882782498684698636) (lf 15906480301) (lf 15906480301)) (lf 89620801191966)) (node (node (lf 303139) (lf 1135012667535654952) (lf 303139) (lf 303139)) (node (lf 8707854109071898132620) (lf 140754333794312) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1144050111280234678) (lf 891802892078989348) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 918841537910636588)) (node (node (lf 1071961176664260750) (lf 7822338316140471222316) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038389123694614) (lf 1130538757407031332) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3178761) (lf 107215269199936))) (node (node (node (lf 9597689991) (lf 86866250760222) (lf 9597689991) (lf 9597689991)) (node (lf 532541) (lf 98961281581108) (lf 532541) (lf 532541)) (node (lf 17248821457) (lf 1153003977105915912) (lf 17248821457) (lf 17248821457)) (lf 3473755)) (node (node (lf 5704687637) (lf 9298113863140357341214) (lf 5704687637) (lf 5704687637)) (node (lf 14362927298) (lf 138546787237960) (lf 14362927298) (lf 14362927298)) (node (lf 17248936173) (lf 7305649321597894688782) (lf 17248936173) (lf 17248936173)) (lf 89620801503262)) (node (node (lf 88858040197222780681601030) (lf 1008922871206674472) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523156041) (lf 140747891376140) (lf 44535523156041) (lf 44535523156041)) (node (lf 9445872513900345131228) (lf 891820483057057848) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 864786790463569966)) (node (node (lf 12282388627) (lf 9298167914032467279916) (lf 12282388627) (lf 12282388627)) (node (lf 761931) (lf 108862053597240) (lf 761931) (lf 761931)) (lf 3522845) (lf 1008913531800387648)))) (node (node (node (node (lf 548883) (lf 112163272900684) (lf 548883) (lf 548883)) (node (lf 846776247694688404) (lf 864786791201767470) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510321741) (lf 140754334285892) (lf 6510321741) (lf 6510321741)) (lf 3424565)) (node (node (lf 7453250302387237781643) (lf 7084333437505344225310) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8523341879) (lf 918834384776822838) (lf 8523341879) (lf 8523341879)) (node (lf 7986864231) (lf 1153030365385375752) (lf 7986864231) (lf 7986864231)) (lf 3211631)) (node (node (lf 14429708439) (lf 864786790262095912) (lf 14429708439) (lf 14429708439)) (node (lf 15772262603) (lf 1135024762163740750) (lf 15772262603) (lf 15772262603)) (node (lf 68727329300533) (lf 7674584206371291693076) (lf 68727329300533) (lf 68727329300533)) (lf 100066497314856)) (node (node (lf 11611234443) (lf 810742495758942252) (lf 11611234443) (lf 11611234443)) (node (lf 1744981) (lf 1130494775867523092) (lf 1744981) (lf 1744981)) (node (lf 17249067233) (lf 1153052359644790852) (lf 17249067233) (lf 17249067233)) (lf 107214463942708))) (node (node (node (lf 7158066364012550996100) (lf 138549404860494) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1107989974220062870) (lf 954858784151945262) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6510338135) (lf 140751448006736) (lf 6510338135) (lf 6510338135)) (lf 3260741)) (node (node (lf 5301854223) (lf 819741998432305182) (lf 5301854223) (lf 5301854223)) (node (lf 140750441922748) (lf 918839882334961728) (lf 140750441922748) (lf 140750441922748)) (node (lf 68726792478797) (lf 7674485122781442850828) (lf 68726792478797) (lf 68726792478797)) (lf 3441021)) (node (node (lf 156136825651212) (lf 1135006070465789992) (lf 156136825651212) (lf 156136825651212)) (node (lf 114912724082885) (lf 882790748243132424) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826975031351) (lf 1153035863883120662) (lf 69826975031351) (lf 69826975031351)) (lf 139648916504616)) (node (node (lf 1062944631225090188) (lf 864785691690139692) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098999269653250196) (lf 1130538756467507222) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3260675) (lf 140753998102616) (lf 3260675) (lf 3260675)) (lf 918841538581725238))) (node (node (node (lf 13221601413) (lf 1144031961552699459) (lf 13221601413) (lf 13221601413)) (node (lf 1564843) (lf 819754093060210740) (lf 1564843) (lf 1564843)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297)) (lf 3457359)) (node (node (lf 106505) (lf 1134993975838048286) (lf 106505) (lf 106505)) (node (lf 117111747289221) (lf 9298122889031309770816) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324271) (lf 1153030365653811212) (lf 69826438324271) (lf 69826438324271)) (lf 783715955963707422)) (node (node (lf 1351843) (lf 123151745351720) (lf 1351843) (lf 1351843)) (node (lf 61028331806791) (lf 738675560435449868) (lf 61028331806791) (lf 61028331806791)) (node (lf 2105589) (lf 9076734923155465437220) (lf 2105589) (lf 2105589)) (lf 954870334929666092)) (node (node (lf 385069) (lf 9371864818334892130348) (lf 385069) (lf 385069)) (node (lf 1108007568553951430) (lf 91269867438118) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457297) (lf 105558351282211))) (node (node (node (lf 10134610055) (lf 1008893184392364062) (lf 10134610055) (lf 10134610055)) (node (lf 8389107765) (lf 9371864822732938641460) (lf 8389107765) (lf 8389107765)) (node (lf 843843) (lf 738665111585325064) (lf 843843) (lf 843843)) (lf 3375457)) (node (node (lf 12147925125) (lf 9371909846634584522782) (lf 12147925125) (lf 12147925125)) (node (lf 44535120453701) (lf 1144030862041055304) (lf 44535120453701) (lf 44535120453701)) (node (lf 17248936145) (lf 747675609374965774) (lf 17248936145) (lf 17248936145)) (lf 954849988058832926)) (node (node (lf 100067236438178) (lf 1135024762163740712) (lf 100067236438178) (lf 100067236438178)) (node (lf 6510223439) (lf 738675560569667598) (lf 6510223439) (lf 6510223439)) (node (lf 9335178535360133824700) (lf 936857579513495608) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 918841538044854318)) (node (node (lf 1482805) (lf 7084360467899201519662) (lf 1482805) (lf 1482805)) (node (lf 1810643) (lf 10402594872) (lf 1810643) (lf 1810643)) (lf 3473695) (lf 1144019866924613667)))) (node (node (node (node (lf 1204357) (lf 1008918473160097859) (lf 1204357) (lf 1204357)) (node (lf 1098981675319459988) (lf 9298023799943902789678) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 761941) (lf 138001997561926) (lf 761941) (lf 761941)) (lf 3359035)) (node (node (lf 368653) (lf 7822203200455068467230) (lf 368653) (lf 368653)) (node (lf 12953575607) (lf 1008906378532208694) (lf 12953575607) (lf 12953575607)) (node (lf 7986798631) (lf 1062924286098604040) (lf 7986798631) (lf 7986798631)) (lf 3482023)) (node (node (lf 118209782210711) (lf 954858784151683112) (lf 118209782210711) (lf 118209782210711)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 16443662549) (lf 1153030366190682132) (lf 16443662549) (lf 16443662549)) (lf 13086818344)) (node (node (lf 15771984011) (lf 8264952087519248678956) (lf 15771984011) (lf 15771984011)) (node (lf 48933972254741) (lf 85222083985428) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105597) (lf 140750776631366) (lf 2105597) (lf 2105597)) (lf 1008905279020490804))) (node (node (node (lf 4630585349) (lf 139651063988302) (lf 4630585349) (lf 4630585349)) (node (lf 35737953542185) (lf 1144009971320078382) (lf 35737953542185) (lf 35737953542185)) (node (lf 6376054863) (lf 17181139032) (lf 6376054863) (lf 6376054863)) (lf 3211591)) (node (node (lf 96217938911367) (lf 9371765731446508404766) (lf 96217938911367) (lf 96217938911367)) (node (lf 614467) (lf 9298077853035035983936) (lf 614467) (lf 614467)) (node (lf 13429720636300764741676) (lf 6051207673089068548108) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3359103)) (node (node (lf 10671546511) (lf 1008906378532012072) (lf 10671546511) (lf 10671546511)) (node (lf 114912724033677) (lf 936833943771676680) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114783987) (lf 1153012775078117412) (lf 17114783987) (lf 17114783987)) (lf 810742495423397932)) (node (node (lf 3154436111) (lf 9298023798844391161900) (lf 3154436111) (lf 3154436111)) (node (lf 48934106488855) (lf 882795697320525860) (lf 48934106488855) (lf 48934106488855)) (lf 3326211) (lf 954870335600754742))) (node (node (node (lf 1105927) (lf 1144037459110920259) (lf 1105927) (lf 1105927)) (node (lf 1466523) (lf 864790089333997620) (lf 1466523) (lf 1466523)) (node (lf 1585320401457348696) (lf 6124958618387998687240) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3359063)) (node (node (lf 1225023080049508360) (lf 7896125284738862252062) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 954875284410613892) (lf 9372081002112122585152) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438094895) (lf 6051198666989325418510) (lf 69826438094895) (lf 69826438094895)) (lf 864780749256523806)) (node (node (lf 1351717) (lf 963882476215304232) (lf 1351717) (lf 1351717)) (node (lf 61028197556239) (lf 882790748511567884) (lf 61028197556239) (lf 61028197556239)) (node (lf 2072827) (lf 882796790993584166) (lf 2072827) (lf 2072827)) (lf 1144008871808172067)) (node (node (lf 532525) (lf 1135001672419491884) (lf 532525) (lf 532525)) (node (lf 1108007568553853078) (lf 1130517866820010022) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3277079) (lf 954868685058244672))) (node (node (node (lf 13355901063) (lf 6641602572536254922782) (lf 13355901063) (lf 13355901063)) (node (lf 12953559221) (lf 9298122882434240004148) (lf 12953559221) (lf 12953559221)) (node (lf 106994141370981130044981282) (lf 747672310840082440) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 1237015) (lf 819749693805658152) (lf 1237015) (lf 1237015)) (node (lf 44535120453641) (lf 1144052852273938504) (lf 44535120453641) (lf 44535120453641)) (node (lf 140753462198480) (lf 140747018272782) (lf 140753462198480) (lf 140753462198480)) (lf 1008893184392585246)) (node (node (lf 2751782949) (lf 1144052852273938472) (lf 2751782949) (lf 2751782949)) (node (lf 6510223433) (lf 1130511268139532302) (lf 6510223433) (lf 6510223433)) (node (lf 14093884496544365527102) (lf 140751447654456) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 954858784151855150)) (node (node (lf 64325255864341) (lf 7822230230848925761582) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827027) (lf 891820488761327684) (lf 1827027) (lf 1827027)) (lf 3195173) (lf 112155286896707)))) (node (node (node (node (lf 1204359) (lf 1135019269370642508) (lf 1204359) (lf 1204359)) (node (lf 65424767508503) (lf 954858784151896110) (lf 65424767508503) (lf 65424767508503)) (node (lf 15101305045) (lf 1130538759688732742) (lf 15101305045) (lf 15101305045)) (lf 3375425)) (node (node (lf 112711552835717) (lf 9371729702649489375262) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292335) (lf 9372080996614564446262) (lf 12819292335) (lf 12819292335)) (node (lf 7315742763) (lf 1153052355618258952) (lf 7315742763) (lf 7315742763)) (lf 3252619)) (node (node (lf 1220745) (lf 1144009971319816232) (lf 1220745) (lf 1220745)) (node (lf 44535388872717) (lf 9372081019704308629600) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980549845) (lf 1153055654958497812) (lf 16980549845) (lf 16980549845)) (lf 116561319460904)) (node (node (lf 3020201997) (lf 819749695013699628) (lf 3020201997) (lf 3020201997)) (node (lf 102762089264516544363790356) (lf 1130493676490096662) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 17249050817) (lf 1107999865461997648) (lf 17249050817) (lf 17249050817)) (lf 1144013269854871604))) (node (node (node (lf 4630683653) (lf 1008922877850550356) (lf 4630683653) (lf 4630683653)) (node (lf 1007679) (lf 9371900848231422787630) (lf 1007679) (lf 1007679)) (node (lf 6375989279) (lf 1130534364192292972) (lf 6375989279) (lf 6375989279)) (lf 3342663)) (node (node (lf 95668115988618) (lf 7822284265248361283614) (lf 95668115988618) (lf 95668115988618)) (node (lf 1663171) (lf 1008911876090347584) (lf 1663171) (lf 1663171)) (node (lf 139104127639757) (lf 738667310608580620) (lf 139104127639757) (lf 139104127639757)) (lf 3473791)) (node (node (lf 1581215) (lf 105558351282216) (lf 1581215) (lf 1581215)) (node (lf 130305886822541) (lf 1062934733338279944) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927)) (lf 94562832375852)) (node (node (lf 131403384938639) (lf 954857684640268332) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426780905495) (lf 1062939682415673380) (lf 65426780905495) (lf 65426780905495)) (lf 3482023) (lf 1135007169977540662))) (node (node (node (lf 4764852231) (lf 774706000279437342) (lf 4764852231) (lf 4764852231)) (node (lf 9224227824150015983770) (lf 7896071253637961613364) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 639585919782993928) (lf 15101321425) (lf 15101321425)) (lf 3342681)) (node (node (lf 7748434236364146507923) (lf 1008893184392675358) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 56630687948871) (lf 1135019264605519944) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718383) (lf 675618015336906766) (lf 17114718383) (lf 17114718383)) (lf 107212987498526)) (node (node (lf 99517413499013) (lf 116553870327848) (lf 99517413499013) (lf 99517413499013)) (node (lf 100949364644900102929465358) (lf 85221547114508) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2072701) (lf 1153030367398641702) (lf 2072701) (lf 2072701)) (lf 810743594935025710)) (node (node (lf 92487031301390908245950482) (lf 9371900847131911159852) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287348809) (lf 1130538757541249062) (lf 53332287348809) (lf 53332287348809)) (lf 3391773) (lf 963875879145463872))) (node (node (node (lf 4899282953) (lf 774706002561171486) (lf 4899282953) (lf 4899282953)) (node (lf 16980091061) (lf 864791189248278582) (lf 16980091061) (lf 16980091061)) (node (lf 1597603) (lf 936823494652919816) (lf 1597603) (lf 1597603)) (lf 3228003)) (node (node (lf 10256777044239291965458) (lf 94563234840616) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 48933166948361) (lf 9298113888429124780108) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577896691) (lf 1153029266276384782) (lf 16577896691) (lf 16577896691)) (lf 1144003926154002462)) (node (node (lf 2751782921) (lf 7527055302971760164908) (lf 2751782921) (lf 2751782921)) (node (lf 5839167571) (lf 85221681332238) (lf 5839167571) (lf 5839167571)) (node (lf 9445881521099733975230) (lf 140753863868472) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 1135002771931029550)) (node (node (lf 93091568025196665124454420) (lf 819750794525327406) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1728715) (lf 107762542116932) (lf 1728715) (lf 1728715)) (lf 3162407) (lf 116553870278723))))) (node (node (node (node (node (lf 548869) (lf 138546787188803) (lf 548869) (lf 548869)) (node (lf 134702859460773) (lf 9371765740242601426990) (lf 134702859460773) (lf 134702859460773)) (node (lf 9224371956932425629850) (lf 1130534361507938372) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3195179)) (node (node (lf 5033271307) (lf 9371720695450234617886) (lf 5033271307) (lf 5033271307)) (node (lf 4362592287) (lf 1008906378532159542) (lf 4362592287) (lf 4362592287)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549)) (lf 3260781)) (node (node (lf 14429642899) (lf 1144008871808172072) (lf 14429642899) (lf 14429642899)) (node (lf 7181295691) (lf 9372081008709192351820) (lf 7181295691) (lf 7181295691)) (node (lf 68727329415253) (lf 1153035863346249742) (lf 68727329415253) (lf 68727329415253)) (lf 95668450738216)) (node (node (lf 3825541129) (lf 9297942734051098345516) (lf 3825541129) (lf 3825541129)) (node (lf 14430134419) (lf 140754333843470) (lf 14430134419) (lf 14430134419)) (node (lf 141304359002337) (lf 1153035866970128452) (lf 141304359002337) (lf 141304359002337)) (lf 98966985834548))) (node (node (node (lf 1597579) (lf 117653516173379) (lf 1597579) (lf 1597579)) (node (lf 1107989974220161190) (lf 7896125293534955274286) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353229) (lf 138002668650576) (lf 16980353229) (lf 16980353229)) (lf 3178821)) (node (node (lf 112161729912964) (lf 9297969747952281223198) (lf 112161729912964) (lf 112161729912964)) (node (lf 17114325151) (lf 1008911876090298432) (lf 17114325151) (lf 17114325151)) (node (lf 16040943787) (lf 639588116658765836) (lf 16040943787) (lf 16040943787)) (lf 3375485)) (node (node (lf 156134677839884) (lf 954862082686615592) (lf 156134677839884) (lf 156134677839884)) (node (lf 100344827939109294114947084) (lf 1130493675550572552) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2023543) (lf 140747555143702) (lf 2023543) (lf 2023543)) (lf 138549404860456)) (node (node (lf 130303739076749) (lf 9371765739143089799212) (lf 130303739076749) (lf 130303739076749)) (node (lf 1098999269653364884) (lf 1130512368188047382) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 140753326932056) (lf 3187075) (lf 3187075)) (lf 100066497462326))) (node (node (node (lf 13221568645) (lf 1008923970718318659) (lf 13221568645) (lf 13221568645)) (node (lf 1548443) (lf 9371954891426951331886) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 140754334695542) (lf 17114587351) (lf 17114587351)) (lf 3391821)) (node (node (lf 5435940877) (lf 86866653675550) (lf 5435940877) (lf 5435940877)) (node (lf 97926681079912863791333380) (lf 9298113881832055013440) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127393965) (lf 1153029266142167052) (lf 139104127393965) (lf 139104127393965)) (lf 107212987236382)) (node (node (lf 319523) (lf 1144019866924613672) (lf 319523) (lf 319523)) (node (lf 8707854107422429315212) (lf 698136016963354636) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17249001717) (lf 9076689887159191650340) (lf 17249001717) (lf 17249001717)) (lf 94568939372588)) (node (node (lf 1071961176664227982) (lf 7896125292435443646508) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116164807) (lf 140748495478820) (lf 135804116164807) (lf 135804116164807)) (lf 3293449) (lf 918839888039215168))) (node (node (node (lf 10134560903) (lf 918821190502776862) (lf 10134560903) (lf 10134560903)) (node (lf 8389140541) (lf 1008905279020531764) (lf 8389140541) (lf 8389140541)) (node (lf 1153045214564942032) (lf 7231862342004387381256) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3490139)) (node (node (lf 10182981059645083369476) (lf 9371900839435329765406) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 13356253318) (lf 139646433083464) (lf 13356253318) (lf 13356253318)) (node (lf 16040960209) (lf 7674584203072756809742) (lf 16040960209) (lf 16040960209)) (lf 86866653634590)) (node (node (lf 88859811084653856798556166) (lf 1135023662652096552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 53331750412365) (lf 140754333827084) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445872513900345131196) (lf 936856480001851448) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 878307492130979886)) (node (node (lf 16308953267) (lf 9371954890327439704108) (lf 16308953267) (lf 16308953267)) (node (lf 778315) (lf 138001997414456) (lf 778315) (lf 778315)) (lf 3359007) (lf 1135012670153392192)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954875276826345539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675319574692) (lf 7822284274044454305838) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8389402717) (lf 936857584546742342) (lf 8389402717) (lf 8389402717)) (lf 3424567)) (node (node (lf 1155085) (lf 783713201413275678) (lf 1155085) (lf 1155085)) (node (lf 4228243487) (lf 7822338321638029361206) (lf 4228243487) (lf 4228243487)) (node (lf 7449927751) (lf 936823495189987336) (lf 7449927751) (lf 7449927751)) (lf 3244399)) (node (node (lf 12282159239) (lf 95662343831592) (lf 12282159239) (lf 12282159239)) (node (lf 13758980235) (lf 1144031961552699470) (lf 13758980235) (lf 13758980235)) (node (lf 68727329169461) (lf 140747420925972) (lf 68727329169461) (lf 68727329169461)) (lf 100060054863912)) (node (node (lf 15772000427) (lf 7527082324569524437036) (lf 15772000427) (lf 15772000427)) (node (lf 46734814781461) (lf 85222083723284) (lf 46734814781461) (lf 46734814781461)) (node (lf 17249067201) (lf 1153055658179723332) (lf 17249067201) (lf 17249067201)) (lf 954862082686738484))) (node (node (node (lf 1089541) (lf 138546787237955) (lf 1089541) (lf 1089541)) (node (lf 35737953558581) (lf 963865983540903982) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338127) (lf 140754334384208) (lf 6510338127) (lf 6510338127)) (lf 3293509)) (node (node (lf 5301985295) (lf 7527091324072197799966) (lf 5301985295) (lf 5301985295)) (node (lf 1597507) (lf 7822338327135587500096) (lf 1597507) (lf 1597507)) (node (lf 68726792478765) (lf 639588118806249484) (lf 68726792478765) (lf 68726792478765)) (lf 3473789)) (node (node (lf 1302559) (lf 864791188308672552) (lf 1302559) (lf 1302559)) (node (lf 130305886871749) (lf 1130511267736879112) (lf 130305886871749) (lf 130305886871749)) (node (lf 65427854778423) (lf 140747555405846) (lf 65427854778423) (lf 65427854778423)) (lf 783720904101576748)) (node (node (lf 1062952877763674252) (lf 7822284272944942678060) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1761367) (lf 140754333909014) (lf 1761367) (lf 1761367)) (node (lf 3285391) (lf 1153055660864077932) (lf 3285391) (lf 3285391)) (lf 100066497511478))) (node (node (node (lf 11074183301) (lf 1144031966183538774) (lf 11074183301) (lf 11074183301)) (node (lf 1564827) (lf 7896026217641687826484) (lf 1564827) (lf 1564827)) (node (lf 53332690018385) (lf 7674476113383164837896) (lf 53332690018385) (lf 53332690018385)) (lf 3391829)) (node (node (lf 5435924489) (lf 1144001175227007006) (lf 5435924489) (lf 5435924489)) (node (lf 116561924366530) (lf 9371909865326282195008) (lf 116561924366530) (lf 116561924366530)) (node (lf 69826438291535) (lf 936825694213242892) (lf 69826438291535) (lf 69826438291535)) (lf 783713201077731358)) (node (node (lf 1368227) (lf 138546787188776) (lf 1368227) (lf 1368227)) (node (lf 44535523106831) (lf 1130493675819008012) (lf 44535523106831) (lf 44535523106831)) (node (lf 17181884660) (lf 1153035864822644772) (lf 17181884660) (lf 17181884660)) (lf 963864884028997667)) (node (node (lf 385065) (lf 954857684640317484) (lf 385065) (lf 385065)) (node (lf 999917328870719638) (lf 137999849816102) (lf 999917328870719638) (lf 999917328870719638)) (lf 3277077) (lf 105564055650368))) (node (node (node (lf 11208351879) (lf 1134993975837786142) (lf 11208351879) (lf 11208351879)) (node (lf 499757) (lf 1144013269854961716) (lf 499757) (lf 499757)) (node (lf 942187) (lf 1153011673687425032) (lf 942187) (lf 942187)) (lf 3408225)) (node (node (lf 14295408773) (lf 9372080983420424912926) (lf 14295408773) (lf 14295408773)) (node (lf 48933166964805) (lf 1135024762163740744) (lf 48933166964805) (lf 48933166964805)) (node (lf 2105581) (lf 1153012773601722382) (lf 2105581) (lf 2105581)) (lf 954870333990141982)) (node (node (lf 95668720124038) (lf 1144031961552699432) (lf 95668720124038) (lf 95668720124038)) (node (lf 53331750395977) (lf 747682759824424974) (lf 53331750395977) (lf 53331750395977)) (node (lf 2089087) (lf 108857557303352) (lf 2089087) (lf 2089087)) (lf 95668451000366)) (node (node (lf 64324987412501) (lf 810743595270570030) (lf 64324987412501) (lf 64324987412501)) (node (lf 1810635) (lf 138005084799032) (lf 1810635) (lf 1810635)) (lf 3490079) (lf 1144019869408149568)))) (node (node (node (node (lf 1335429) (lf 1008918479804039244) (lf 1335429) (lf 1335429)) (node (lf 1499191) (lf 9371810776238875213870) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 1062958374113345606) (lf 8389369933) (lf 8389369933)) (lf 3391803)) (node (node (lf 630797) (lf 7895990176750040891422) (lf 630797) (lf 630797)) (node (lf 12953575599) (lf 1135007169977630774) (lf 12953575599) (lf 12953575599)) (node (lf 6912794663) (lf 1071931485487562760) (lf 6912794663) (lf 6912794663)) (lf 3277173)) (node (node (lf 7896026205551422750854) (lf 963865983540641832) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 59928820162635) (lf 9298167937122211463254) (lf 59928820162635) (lf 59928820162635)) (node (lf 16443662517) (lf 936830092259754004) (lf 16443662517) (lf 16443662517)) (lf 112163272884264)) (node (node (lf 1417261) (lf 9297969755648862617644) (lf 1417261) (lf 1417261)) (node (lf 64327403610133) (lf 1130537656821645332) (lf 64327403610133) (lf 64327403610133)) (node (lf 17249050849) (lf 1153051260267364422) (lf 17249050849) (lf 17249050849)) (lf 1008913530995081268))) (node (node (node (lf 1409392645) (lf 963886874261880899) (lf 1409392645) (lf 1409392645)) (node (lf 1405154423445291048) (lf 7896161322331974303790) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8523604055) (lf 17180876888) (lf 8523604055) (lf 8523604055)) (lf 3227975)) (node (node (lf 783713206178758790) (lf 864777994706092062) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 680003) (lf 9371864829330008408128) (lf 680003) (lf 680003)) (node (lf 16980484331) (lf 7674521151578461880332) (lf 16980484331) (lf 16980484331)) (lf 3383707)) (node (node (lf 14966579351) (lf 1135007169977434152) (lf 14966579351) (lf 14966579351)) (node (lf 130306155323533) (lf 1130517864806744072) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880279) (lf 936838887815708708) (lf 16577880279) (lf 16577880279)) (lf 819749701120606252)) (node (node (lf 7449468967) (lf 9371810775139363586092) (lf 7449468967) (lf 7449468967)) (node (lf 65426915254295) (lf 936838892849070116) (lf 65426915254295) (lf 65426915254295)) (lf 3350935) (lf 963870381587324982))) (node (node (node (lf 1543577607) (lf 1144052854756982908) (lf 1543577607) (lf 1543577607)) (node (lf 2056371) (lf 7527136372163099492404) (lf 2056371) (lf 2056371)) (node (lf 1585320401457348688) (lf 7231763262812585050120) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424599)) (node (node (lf 1543675923) (lf 9298077834343338311710) (lf 1543675923) (lf 1543675923)) (node (lf 1630279) (lf 112155421147208) (lf 1630279) (lf 1630279)) (node (lf 13503516619794991923246) (lf 6051207674188580175886) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 864777994370547742)) (node (node (lf 88255274414894044227608610) (lf 1008918473160097832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 61028197523471) (lf 1130511268005314572) (lf 61028197523471) (lf 61028197523471)) (node (lf 2089211) (lf 936839987327336486) (lf 2089211) (lf 2089211)) (lf 1144008874291871788)) (node (node (lf 532521) (lf 1144008871808450604) (lf 532521) (lf 532521)) (node (lf 9076798001593970114710) (lf 137999850078246) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3293463) (lf 954868679756505152))) (node (node (node (lf 13356032135) (lf 7084324430306089467934) (lf 13356032135) (lf 13356032135)) (node (lf 12953559213) (lf 9372080995515052818484) (lf 12953559213) (lf 12953559213)) (node (lf 1990891) (lf 1153012773199069192) (lf 1990891) (lf 1990891)) (lf 3539297)) (node (node (lf 47832447049751) (lf 864785690750451752) (lf 47832447049751) (lf 47832447049751)) (node (lf 48933166964745) (lf 963882476215320652) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990771) (lf 7305793436785970806798) (lf 1990771) (lf 1990771)) (lf 1134996726899245086)) (node (node (lf 31338833174565) (lf 6641611587432091074604) (lf 31338833174565) (lf 31338833174565)) (node (lf 15101206733) (lf 891797947900542990) (lf 15101206733) (lf 15101206733)) (node (lf 115457101795695841518534718) (lf 17180590136) (lf 115457101795695841518534718) (lf 115457101795695841518534718)) (lf 1008901984982138926)) (node (node (lf 64324987297813) (lf 8264952088618760306734) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827019) (lf 1130512371275055172) (lf 1827019) (lf 1827019)) (lf 3227941) (lf 112163272884296)))) (node (node (node (node (lf 1335431) (lf 1144026463994478659) (lf 1335431) (lf 1335431)) (node (lf 65424633159703) (lf 963865983540854830) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101305037) (lf 140750777180230) (lf 15101305037) (lf 15101305037)) (lf 3408193)) (node (node (lf 94567463469188) (lf 7084360459103108497438) (lf 94567463469188) (lf 94567463469188)) (node (lf 12819292319) (lf 918839882200711232) (lf 12819292319) (lf 12819292319)) (node (lf 7449960523) (lf 1153055654153191432) (lf 7449960523) (lf 7449960523)) (lf 3309943)) (node (node (lf 10067542152) (lf 864790088797028392) (lf 10067542152) (lf 10067542152)) (node (lf 59928820162573) (lf 698134917183275016) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980549813) (lf 7305649325995941199894) (lf 16980549813) (lf 16980549813)) (lf 117660831105064)) (node (node (lf 7315234853) (lf 7822239236948668891180) (lf 7315234853) (lf 7315234853)) (node (lf 102762974726248130400632852) (lf 1130494776001740822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141304224555201) (lf 140751447720016) (lf 141304224555201) (lf 141304224555201)) (lf 1144021519816441908))) (node (node (node (lf 4630814725) (lf 1135023665269669972) (lf 4630814725) (lf 4630814725)) (node (lf 11585104751533025017898) (lf 8265105211006091182126) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 8523603999) (lf 140753327054956) (lf 8523603999) (lf 8523603999)) (lf 3457353)) (node (node (lf 95668115988614) (lf 7896071241543333707806) (lf 95668115988614) (lf 95668115988614)) (node (lf 1728707) (lf 1135012667535769664) (lf 1728707) (lf 1728707)) (node (lf 130307900154029) (lf 140746884055052) (lf 130307900154029) (lf 130307900154029)) (lf 3506559)) (node (node (lf 1843359) (lf 954868679756480552) (lf 1843359) (lf 1843359)) (node (lf 8707854109071898132676) (lf 1071941932593037320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577650871) (lf 882795692824231972) (lf 16577650871) (lf 16577650871)) (lf 107213927022636)) (node (node (lf 855780147877691534) (lf 1008900880974020652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 1130533259848810532) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795) (lf 1144014371850010678))) (node (node (node (lf 2617434119) (lf 783713199668396062) (lf 2617434119) (lf 2617434119)) (node (lf 1548349) (lf 8265006135112823734324) (lf 1548349) (lf 1548349)) (node (lf 17248821471) (lf 8781289765007005958152) (lf 17248821471) (lf 17248821471)) (lf 3359067)) (node (node (lf 1220629) (lf 1134993975838097438) (lf 1220629) (lf 1220629)) (node (lf 47834057990151) (lf 1144026463994478664) (lf 47834057990151) (lf 47834057990151)) (node (lf 140203773485231) (lf 6125057700878335901710) (lf 140203773485231) (lf 140203773485231)) (lf 918823944785068062)) (node (node (lf 94569074278532) (lf 117653516173352) (lf 94569074278532) (lf 94569074278532)) (node (lf 100949364644900102929432590) (lf 1062934733606715404) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 14020088513050675216444) (lf 936839987864404006) (lf 14020088513050675216444) (lf 14020088513050675216444)) (lf 878300895061114926)) (node (node (lf 12282405043) (lf 8265105209906579554348) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 140754334040102) (lf 53332287332425) (lf 53332287332425)) (lf 3440925) (lf 963877535526600768))) (node (node (node (lf 9740205152082650513412) (lf 7822194193255813709854) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16980091053) (lf 7822284278442500816950) (lf 16980091053) (lf 16980091053)) (node (lf 133056612024482) (lf 140746615619592) (lf 133056612024482) (lf 133056612024482)) (lf 3309923)) (node (node (lf 10256777044238822162438) (lf 954857684640038952) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 48933703852041) (lf 9371900864724097204300) (lf 48933703852041) (lf 48933703852041)) (node (lf 16443662547) (lf 7674737325460087685134) (lf 16443662547) (lf 16443662547)) (lf 1144001175226966046)) (node (node (lf 31338833174537) (lf 783720898397323308) (lf 31338833174537) (lf 31338833174537)) (node (lf 14430150867) (lf 1062934733740933134) (lf 14430150867) (lf 14430150867)) (node (lf 9445881521099197104318) (lf 7674737355146901635140) (lf 9445881521099197104318) (lf 9445881521099197104318)) (lf 1135014320159031342)) (node (node (lf 99517816152213) (lf 7822239238048180518958) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056403) (lf 138001863344196) (lf 2056403) (lf 2056403)) (lf 3211559) (lf 116561319460936))))) (node (node (node (node (node (lf 155655) (lf 138551552344136) (lf 155655) (lf 155655)) (node (lf 134702859460757) (lf 864786790799114286) (lf 134702859460757) (lf 134702859460757)) (node (lf 1810525) (lf 140750642962500) (lf 1810525) (lf 1810525)) (lf 3326251)) (node (node (lf 5033287691) (lf 6641611579735509680158) (lf 5033287691) (lf 5033287691)) (node (lf 8523358271) (lf 1135007169977581622) (lf 8523358271) (lf 8523358271)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517)) (lf 3309933)) (node (node (lf 10671546503) (lf 810743593928343592) (lf 10671546503) (lf 10671546503)) (node (lf 5302214667) (lf 1135023662652096590) (lf 5302214667) (lf 5302214667)) (node (lf 68727329415221) (lf 140747018534926) (lf 68727329415221) (lf 68727329415221)) (lf 107214061027368)) (node (node (lf 90068884478223274941366282) (lf 9371729710346070769708) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16309182611) (lf 1130485979774369812) (lf 16309182611) (lf 16309182611)) (node (lf 141304359002305) (lf 140750642413636) (lf 141304359002305) (lf 141304359002305)) (lf 107214463893556))) (node (node (node (lf 1335443) (lf 117660831105102) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161174) (lf 8265060175009817395246) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1135030266232471756) (lf 1062963871671484496) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3195205)) (node (node (lf 1171471) (lf 9371756724247253647390) (lf 1171471) (lf 1171471)) (node (lf 1581121) (lf 1135012667535720512) (lf 1581121) (lf 1581121)) (node (lf 9224444023324234301610) (lf 7231763265011608305676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391869)) (node (node (lf 156136825323532) (lf 963869282075574312) (lf 156136825323532) (lf 156136825323532)) (node (lf 100344827939107644646129676) (lf 747682759421771784) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 69826975260759) (lf 1153030366324899862) (lf 69826975260759) (lf 69826975260759)) (lf 138546787147816)) (node (node (lf 846771849111306380) (lf 864785691287486508) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 137998776336406) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 140753461166168) (lf 3195139) (lf 3195139)) (lf 107214598111286))) (node (node (node (lf 10000375941) (lf 1135024764781297750) (lf 10000375941) (lf 10000375941)) (node (lf 2056381) (lf 9372080992216517935150) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 5239505895649074839560) (lf 14967038111) (lf 14967038111)) (lf 3457357)) (node (node (lf 122889) (lf 954849988058873886) (lf 122889) (lf 122889)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 7674737324360576057356) (lf 1957999) (lf 1957999)) (lf 774708756708950046)) (node (node (lf 352291) (lf 112155286896680) (lf 352291) (lf 352291)) (node (lf 8707854109071898083468) (lf 698139315498287116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023669) (lf 1153030367264423972) (lf 2023669) (lf 2023669)) (lf 107213927071788)) (node (node (lf 8781505959233624260750) (lf 8265060173910305767468) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804653068487) (lf 140748495216676) (lf 135804653068487) (lf 135804653068487)) (lf 3375377) (lf 918839882200670272))) (node (node (node (lf 11208302727) (lf 86866653413406) (lf 11208302727) (lf 11208302727)) (node (lf 4094074925) (lf 1144013269854912564) (lf 4094074925) (lf 4094074925)) (node (lf 827459) (lf 7305649318299359805448) (lf 827459) (lf 827459)) (lf 3539291)) (node (node (lf 12147925139) (lf 8265105202209998159902) (lf 12147925139) (lf 12147925139)) (node (lf 117661100425350) (lf 963886874261880904) (lf 117661100425350) (lf 117661100425350)) (node (lf 2105583) (lf 738668410120208398) (lf 2105583) (lf 2105583)) (lf 107212987547678)) (node (node (lf 88859811120682653817520134) (lf 1144030862041055272) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465229) (lf 698139315632504846) (lf 5436465229) (lf 5436465229)) (node (lf 9445872513900345000124) (lf 107758045659192) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 107214061240366)) (node (node (lf 16308920467) (lf 9372080991117006307372) (lf 16308920467) (lf 16308920467)) (node (lf 12765696389844770111562) (lf 114359611818040) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3408159) (lf 1135012667535679552)))) (node (node (node (node (lf 1106053) (lf 963882476215304259) (lf 1106053) (lf 1106053)) (node (lf 1098981675319574676) (lf 7896071250339426730030) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 794717) (lf 1130517868967493702) (lf 794717) (lf 794717)) (lf 3178809)) (node (node (lf 106507) (lf 7527055295275178770462) (lf 106507) (lf 106507)) (node (lf 8523341871) (lf 7896125297933001785398) (lf 8523341871) (lf 8523341871)) (node (lf 7449927719) (lf 9076734907762302648328) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 14429642887) (lf 918829986595848232) (lf 14429642887) (lf 14429642887)) (node (lf 15772246155) (lf 1144052852273938510) (lf 15772246155) (lf 15772246155)) (node (lf 13724904574675183108148) (lf 1153029266679037972) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 105564055535656)) (node (node (lf 11745452171) (lf 810742496161595436) (lf 11745452171) (lf 11745452171)) (node (lf 64327135158293) (lf 137998641856532) (lf 64327135158293) (lf 64327135158293)) (node (lf 17249067233) (lf 936857580050448454) (lf 17249067233) (lf 17249067233)) (lf 954870335466537012))) (node (node (node (lf 1409359877) (lf 138551552344142) (lf 1409359877) (lf 1409359877)) (node (lf 31339772813353) (lf 1008901980485697582) (lf 31339772813353) (lf 31339772813353)) (node (lf 8523620447) (lf 129752774836312) (lf 8523620447) (lf 8523620447)) (lf 3342661)) (node (node (lf 43433863667727) (lf 8264961087021922041886) (lf 43433863667727) (lf 43433863667727)) (node (lf 565315) (lf 7896125303430559924288) (lf 565315) (lf 565315)) (node (lf 68726792429645) (lf 1152999579327774732) (lf 68726792429645) (lf 68726792429645)) (lf 3506557)) (node (node (lf 1288081174635470870) (lf 918834384642424872) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 112713566560397) (lf 891797947497889800) (lf 112713566560397) (lf 112713566560397)) (node (lf 13798732086116386390070) (lf 747687701855387684) (lf 13798732086116386390070) (lf 13798732086116386390070)) (lf 878297596391964716)) (node (node (lf 1062952877763625100) (lf 7896071249239915102252) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 65426915254355) (lf 747687708499165220) (lf 65426915254355) (lf 65426915254355)) (lf 3293443) (lf 954863187500105782))) (node (node (node (lf 13221666949) (lf 1135030259721961539) (lf 13221666949) (lf 13221666949)) (node (lf 2056383) (lf 8264961099116549947444) (lf 2056383) (lf 2056383)) (node (lf 12986944728738600517712) (lf 630578720528236552) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424597)) (node (node (lf 663565) (lf 918821190637289502) (lf 663565) (lf 663565)) (node (lf 112163408068740) (lf 9298167925027583557696) (lf 112163408068740) (lf 112163408068740)) (node (lf 69826438291503) (lf 1153035863212032012) (lf 69826438291503) (lf 69826438291503)) (lf 878297595452440606)) (node (node (lf 1400995) (lf 139646433034280) (lf 1400995) (lf 1400995)) (node (lf 61028331806735) (lf 747682759690207244) (lf 61028331806735) (lf 61028331806735)) (node (lf 1024123) (lf 1107975676206186532) (lf 1024123) (lf 1024123)) (lf 1008900880973979692)) (node (node (lf 532527) (lf 963864884029276204) (lf 532527) (lf 532527)) (node (lf 1108007568553951382) (lf 882796796832153638) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3293461) (lf 105558351306816))) (node (node (node (lf 13355835527) (lf 1144001175226744862) (lf 13355835527) (lf 13355835527)) (node (lf 8389107757) (lf 9371900851529957670964) (lf 8389107757) (lf 8389107757)) (node (lf 876611) (lf 7231871349203642138632) (lf 876611) (lf 876611)) (lf 3473761)) (node (node (lf 14295670933) (lf 783720896249823272) (lf 14295670933) (lf 14295670933)) (node (lf 40136939708425) (lf 1144031961552699464) (lf 40136939708425) (lf 40136939708425)) (node (lf 1941713) (lf 891790796243009550) (lf 1941713) (lf 1941713)) (lf 963857187447791646)) (node (node (lf 100066766635142) (lf 1135030259721961512) (lf 100066766635142) (lf 100066766635142)) (node (lf 5436448841) (lf 85221681070094) (lf 5436448841) (lf 5436448841)) (node (lf 14093884496544902529118) (lf 140750776483896) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 107214061289518)) (node (node (lf 31339638464533) (lf 7527082325669036064814) (lf 31339638464533) (lf 31339638464533)) (node (lf 2056413) (lf 138005219033144) (lf 2056413) (lf 2056413)) (lf 3522847) (lf 1144019866924638272)))) (node (node (node (node (lf 1597573) (lf 1135019267223158860) (lf 1597573) (lf 1597573)) (node (lf 31339772698647) (lf 918829986596061230) (lf 31339772698647) (lf 31339772698647)) (node (lf 761933) (lf 1130533262130511942) (lf 761933) (lf 761933)) (lf 3506491)) (node (node (lf 5167751181) (lf 8264925058224903012382) (lf 5167751181) (lf 5167751181)) (node (lf 12953575583) (lf 9298113876334496874550) (lf 12953575583) (lf 12953575583)) (node (lf 7449976939) (lf 140746615881736) (lf 7449976939) (lf 7449976939)) (lf 3309941)) (node (node (lf 1237141) (lf 1008901980485435432) (lf 1237141) (lf 1237141)) (node (lf 59928551710733) (lf 9371954913417183887446) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104664576213) (lf 1153035863748902932) (lf 139104664576213) (lf 139104664576213)) (lf 10939383848)) (node (node (lf 7315234859) (lf 9371756731943835041836) (lf 7315234859) (lf 7315234859)) (node (lf 64327135043605) (lf 1130538756333289492) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249050817) (lf 1153052359779008582) (lf 17249050817) (lf 17249050817)) (lf 1135006070465912884))) (node (node (node (lf 2483134469) (lf 963886881576763476) (lf 2483134469) (lf 2483134469)) (node (lf 516157) (lf 8265096203806836424750) (lf 516157) (lf 516157)) (node (lf 6376054815) (lf 17181925464) (lf 6376054815) (lf 6376054815)) (lf 3260743)) (node (node (lf 86871016292486) (lf 7527136360068471586846) (lf 86871016292486) (lf 86871016292486)) (node (lf 1614019) (lf 954868679756595264) (lf 1614019) (lf 1614019)) (node (lf 15906726093) (lf 7305649320498383061004) (lf 15906726093) (lf 15906726093)) (lf 3408255)) (node (node (lf 14966579343) (lf 105557948629032) (lf 14966579343) (lf 14966579343)) (node (lf 130306960629957) (lf 85221278679048) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577880247) (lf 140748494667812) (lf 16577880247) (lf 16577880247)) (lf 864785697394393132)) (node (node (lf 7449468943) (lf 918828887084433452) (lf 7449468943) (lf 7449468943)) (node (lf 65426781003847) (lf 1130517866685792292) (lf 65426781003847) (lf 65426781003847)) (lf 3416479) (lf 1008906378532118582))) (node (node (node (lf 2617319431) (lf 1144052852273938499) (lf 2617319431) (lf 2617319431)) (node (lf 1400987) (lf 864790089736650804) (lf 1400987) (lf 1400987)) (node (lf 1585320401457315920) (lf 7305550239107557474312) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3211609)) (node (node (lf 14161191059) (lf 9371864810638310735902) (lf 14161191059) (lf 14161191059)) (node (lf 47834058006599) (lf 954875276826345544) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114718443) (lf 7305586271203111387150) (lf 17114718443) (lf 17114718443)) (lf 878307491057238046)) (node (node (lf 88255274378863047984037892) (lf 1135019264605519912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644900102929465414) (lf 891797947766325260) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056435) (lf 140748628885542) (lf 2056435) (lf 2056435)) (lf 1144008871808360492)) (node (node (lf 1466419) (lf 8265096202707324796972) (lf 1466419) (lf 1466419)) (node (lf 53332287348821) (lf 1062940781927301158) (lf 53332287348821) (lf 53332287348821)) (lf 3326231) (lf 954870336271843392))) (node (node (node (lf 7305658333200028598407) (lf 774706002158518302) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16980123837) (lf 864791188845625398) (lf 16980123837) (lf 16980123837)) (node (lf 1925315) (lf 882780298319167496) (lf 1925315) (lf 1925315)) (lf 3162467)) (node (node (lf 47832446984199) (lf 94562832187432) (lf 47832446984199) (lf 47832446984199)) (node (lf 48933703852101) (lf 1144026463994495052) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986913395) (lf 7674728318260832927758) (lf 7986913395) (lf 7986913395)) (lf 1134993975838007326)) (node (node (lf 22542605918217) (lf 6715398563727063498796) (lf 22542605918217) (lf 22542605918217)) (node (lf 15034097868) (lf 1130512367651176462) (lf 15034097868) (lf 15034097868)) (node (lf 9445881521099734106334) (lf 140753326932024) (lf 9445881521099734106334) (lf 9445881521099734106334)) (lf 1008901980485607470)) (node (node (lf 93089501971846011145191444) (lf 9371756733043346669614) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2056415) (lf 936856485035114564) (lf 2056415) (lf 2056415)) (lf 3309861) (lf 5235081283)))) (node (node (node (node (lf 1597575) (lf 1144026468625399884) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123407855638) (lf 1135002771931070510) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980386013) (lf 140750776918086) (lf 16980386013) (lf 16980386013)) (lf 3506497)) (node (node (lf 112159649513604) (lf 810734799177547806) (lf 112159649513604) (lf 112159649513604)) (node (lf 17114325175) (lf 105558351347776) (lf 17114325175) (lf 17114325175)) (node (lf 16040960235) (lf 5460875833932270125068) (lf 16040960235) (lf 16040960235)) (lf 3449251)) (node (node (lf 1302683) (lf 98960878764072) (lf 1302683) (lf 1302683)) (node (lf 59928551661581) (lf 698136016694919176) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443416757) (lf 7674584207470803320854) (lf 16443416757) (lf 16443416757)) (lf 123156241842216)) (node (node (lf 7315234829) (lf 7896026213243641315372) (lf 7315234829) (lf 7315234829)) (node (lf 134704470204565) (lf 85222217941014) (lf 134704470204565) (lf 134704470204565)) (node (lf 2105569) (lf 1153051260938453072) (lf 2105569) (lf 2105569)) (lf 864791194952532022))) (node (node (node (lf 9463472261) (lf 1135023662652096579) (lf 9463472261) (lf 9463472261)) (node (lf 1564861) (lf 9298122879135705120814) (lf 1564861) (lf 1564861)) (node (lf 15101321431) (lf 140754334613612) (lf 15101321431) (lf 15101321431)) (lf 3162443)) (node (node (lf 783713206178758790) (lf 9298023791147809767454) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1613893) (lf 1144019866924728384) (lf 1613893) (lf 1613893)) (node (lf 16980484301) (lf 7305793435686459179020) (lf 16980484301) (lf 16980484301)) (lf 3539327)) (node (node (lf 1843393) (lf 963875879145439272) (lf 1843393) (lf 1843393)) (node (lf 8117504253868195217548) (lf 1130534357481406472) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 140204310421719) (lf 1153029267752779812) (lf 140204310421719) (lf 140204310421719)) (lf 918828892922937388)) (node (node (lf 1071961176664260774) (lf 1144008871808401452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103366625961301253300994070) (lf 1071946881670430756) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3547567) (lf 105564055601216))) (node (node (node (lf 4764917767) (lf 810734797835272222) (lf 4764917767) (lf 4764917767)) (node (lf 4362575925) (lf 9298023803242437673012) (lf 4362575925) (lf 4362575925)) (node (lf 15101305041) (lf 1152999579059339272) (lf 15101305041) (lf 15101305041)) (lf 3391835)) (node (node (lf 3556941843) (lf 1144001175227056158) (lf 3556941843) (lf 3556941843)) (node (lf 98531217785703672605851654) (lf 116553870327880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 139654017663150) (lf 738668407972724750) (lf 139654017663150) (lf 139654017663150)) (lf 918821190502998046)) (node (node (lf 98967120789636) (lf 123151745400872) (lf 98967120789636) (lf 98967120789636)) (node (lf 100949364644899552838074382) (lf 1130533258238197772) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 14020088513050138345532) (lf 1153035864956862502) (lf 14020088513050138345532) (lf 14020088513050138345532)) (lf 819750800632234030)) (node (node (lf 12148170899) (lf 9298122878036193493036) (lf 12148170899) (lf 12148170899)) (node (lf 1549287205854937160) (lf 107762541953080) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3473693) (lf 1008911880586788928))) (node (node (node (lf 9195012228) (lf 7895981169550786134046) (lf 9195012228) (lf 9195012228)) (node (lf 1564735) (lf 8265006136212335362102) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 7305793433487435923464) (lf 7852630117) (lf 7852630117)) (lf 3342691)) (node (node (lf 10256777044239291965446) (lf 963864884028997672) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 99135164195684672269221896) (lf 8265105227498765598796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16577880275) (lf 891790797451083790) (lf 16577880275) (lf 16577880275)) (lf 1144021518340046878)) (node (node (lf 3825541157) (lf 7822203208151649861676) (lf 3825541157) (lf 3825541157)) (node (lf 16309199059) (lf 1071941932995690510) (lf 16309199059) (lf 16309199059)) (node (lf 9408965512754617893054) (lf 891820484265033796) (lf 9408965512754617893054) (lf 9408965512754617893054)) (lf 878301994975412276)) (node (node (lf 134702322573477) (lf 7896026214343152943150) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728667) (lf 1062957274601717828) (lf 1728667) (lf 1728667)) (lf 3260711) (lf 117660831105096))))) (node (node (node (node (node (lf 548871) (lf 112155421147203) (lf 548871) (lf 548871)) (node (lf 134702322458773) (lf 7527136368864564609070) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 140750642700356) (lf 6510321749) (lf 6510321749)) (lf 3195187)) (node (node (lf 9597722763) (lf 6715398556030482104350) (lf 9597722763) (lf 9597722763)) (node (lf 4228309023) (lf 1144014369366540342) (lf 4228309023) (lf 4228309023)) (node (lf 6778560549) (lf 891787498916200456) (lf 6778560549) (lf 6778560549)) (lf 3342701)) (node (node (lf 12282224791) (lf 819750793317302312) (lf 12282224791) (lf 12282224791)) (node (lf 99740291179273090748661770) (lf 1008923970718318670) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68727329300565) (lf 7674521155976508391444) (lf 68727329300565) (lf 68727329300565)) (lf 98966985670696)) (node (node (lf 11745468587) (lf 7084360466799689891884) (lf 11745468587) (lf 11745468587)) (node (lf 8929188018558074372242) (lf 1130493676355878932) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2105599) (lf 1153051260133146692) (lf 2105599) (lf 2105599)) (lf 918833285130903604))) (node (node (node (lf 1597587) (lf 123151745400899) (lf 1597587) (lf 1597587)) (node (lf 1107986125593821334) (lf 9371864819434403758126) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1826911) (lf 140751448268880) (lf 1826911) (lf 1826911)) (lf 3227973)) (node (node (lf 3154370575) (lf 7084369466302363254814) (lf 3154370575) (lf 3154370575)) (node (lf 1441187619047702584) (lf 1144019866924679232) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1941613) (lf 7305550241306580729868) (lf 1941613) (lf 1941613)) (lf 3416479)) (node (node (lf 156136825651220) (lf 1008905279020367912) (lf 156136825651220) (lf 156136825651220)) (node (lf 100344827939109294114897932) (lf 85221278416904) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826975162455) (lf 936831191771381782) (lf 69826975162455) (lf 69826975162455)) (lf 138551552344104)) (node (node (lf 1062952877763674276) (lf 7527136367765052981292) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 9003002017000365523092) (lf 1062934734277804054) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 140753863868504) (lf 3219847) (lf 3219847)) (lf 918834384642531382))) (node (node (node (lf 11074117765) (lf 1135024762163740739) (lf 11074117765) (lf 11074117765)) (node (lf 1564851) (lf 7084369478396991160372) (lf 1564851) (lf 1564851)) (node (lf 17114587295) (lf 7231754255613330292744) (lf 17114587295) (lf 17114587295)) (lf 3359055)) (node (node (lf 663567) (lf 963857187447832606) (lf 663567) (lf 663567)) (node (lf 97926681115943859833552900) (lf 8265105220901695832128) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 69826438324303) (lf 891789697939456012) (lf 69826438324303) (lf 69826438324303)) (lf 878296495940796446)) (node (node (lf 417827) (lf 5235081256) (lf 417827) (lf 417827)) (node (lf 44535523139655) (lf 698140415009931276) (lf 44535523139655) (lf 44535523139655)) (node (lf 2105591) (lf 936838888352776228) (lf 2105591) (lf 2105591)) (lf 954857684640227372)) (node (node (lf 4362461229) (lf 9298077842039919706156) (lf 4362461229) (lf 4362461229)) (node (lf 135804116066455) (lf 140754334023716) (lf 135804116066455) (lf 135804116066455)) (lf 3408145) (lf 918841539252813888))) (node (node (node (lf 13355786375) (lf 963857187447570462) (lf 13355786375) (lf 13355786375)) (node (lf 499765) (lf 8265060178308352278580) (lf 499765) (lf 499765)) (node (lf 876647) (lf 7674584199774221926408) (lf 876647) (lf 876647)) (lf 3318163)) (node (node (lf 14295408787) (lf 9298122870339612098590) (lf 14295408787) (lf 14295408787)) (node (lf 117661100425350) (lf 1135023662652096584) (lf 117661100425350) (lf 117661100425350)) (node (lf 1958097) (lf 7305658328797149446158) (lf 1958097) (lf 1958097)) (lf 954852741804097566)) (node (node (lf 100617059360903) (lf 1008923970718318632) (lf 100617059360903) (lf 100617059360903)) (node (lf 5436465225) (lf 698140415144149006) (lf 5436465225) (lf 5436465225)) (node (lf 9445872513899808129212) (lf 140750642249784) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 918829986596020270)) (node (node (lf 8929043885775664726162) (lf 6715425586424339398702) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1827037) (lf 138002668585016) (lf 1827037) (lf 1827037)) (lf 3440927) (lf 1135014321366990912)))) (node (node (node (node (lf 1138821) (lf 1008918477656555596) (lf 1138821) (lf 1138821)) (node (lf 1098977826827436180) (lf 8265006131814288850990) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8389369941) (lf 108862053744710) (lf 8389369941) (lf 8389369941)) (lf 3211577)) (node (node (lf 106501) (lf 783713201815928862) (lf 106501) (lf 106501)) (node (lf 8523341855) (lf 9371864823832450269238) (lf 8523341855) (lf 8523341855)) (node (lf 7986798663) (lf 1153035862943596552) (lf 7986798663) (lf 7986798663)) (lf 3309935)) (node (node (lf 14429905047) (lf 95662746484776) (lf 14429905047) (lf 14429905047)) (node (lf 1053954476615417994) (lf 9298122900026426048596) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16980549875) (lf 7674737328758622568468) (lf 16980549875) (lf 16980549875)) (lf 107215269134376)) (node (node (lf 15772016811) (lf 7822230229749414133804) (lf 15772016811) (lf 15772016811)) (node (lf 64327403610181) (lf 891797948303196180) (lf 64327403610181) (lf 64327403610181)) (node (lf 17249067201) (lf 1153035867104346182) (lf 17249067201) (lf 17249067201)) (lf 963869282075697204))) (node (node (node (lf 2483101701) (lf 139646433083459) (lf 2483101701) (lf 2483101701)) (node (lf 35737953558569) (lf 1135002771931119662) (lf 35737953558569) (lf 35737953558569)) (node (lf 6510338079) (lf 138005219033176) (lf 6510338079) (lf 6510338079)) (lf 3162439)) (node (node (lf 96217938911371) (lf 9297978755151535980574) (lf 96217938911371) (lf 96217938911371)) (node (lf 581699) (lf 8265060184905422045248) (lf 581699) (lf 581699)) (node (lf 68726792233005) (lf 666609714423037964) (lf 68726792233005) (lf 68726792233005)) (lf 3539325)) (node (node (lf 1288081174635470862) (lf 100060793061416) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 130306155323589) (lf 1130512367248523272) (lf 130306155323589) (lf 130306155323589)) (node (lf 13798700558169410289718) (lf 7674593222366639472676) (lf 13798700558169410289718) (lf 13798700558169410289718)) (lf 810742501865848876)) (node (node (lf 1433647) (lf 8265006130714777223212) (lf 1433647) (lf 1433647)) (node (lf 65426915254343) (lf 137999715598372) (lf 65426915254343) (lf 65426915254343)) (lf 3318163) (lf 954863182198366262))) (node (node (node (lf 13221798021) (lf 1144037461594194016) (lf 13221798021) (lf 13221798021)) (node (lf 1466539) (lf 9371765743541136310324) (lf 1466539) (lf 1466539)) (node (lf 12986944728738600517712) (lf 1152998479547695112) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3539285)) (node (node (lf 663561) (lf 7822338308443889827870) (lf 663561) (lf 663561)) (node (lf 116561454579844) (lf 9371954901322555981888) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808201775) (lf 140746884317196) (lf 61029808201775) (lf 61029808201775)) (lf 810734798842003486)) (node (node (lf 1466531) (lf 112155421147176) (lf 1466531) (lf 1466531)) (node (lf 61028197556295) (lf 85221546852364) (lf 61028197556295) (lf 61028197556295)) (node (lf 1040507) (lf 140748494929956) (lf 1040507) (lf 1040507)) (lf 1135001675037114412)) (node (node (lf 368681) (lf 1008900880974069804) (lf 368681) (lf 368681)) (node (lf 1108003719927611542) (lf 1130511269750145062) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3162391) (lf 107215269249088))) (node (node (node (lf 11208417415) (lf 6420241643651337650206) (lf 11208417415) (lf 11208417415)) (node (lf 1024061) (lf 8265105214304626065460) (lf 1024061) (lf 1024061)) (node (lf 942147) (lf 7674593206973476683784) (lf 942147) (lf 942147)) (lf 3490145)) (node (node (lf 954862087049461892) (lf 810742494416699432) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 48933703852103) (lf 1144037459110920264) (lf 48933703852103) (lf 48933703852103)) (node (lf 2105553) (lf 78071231610894) (lf 2105553) (lf 2105553)) (lf 963877533244899358)) (node (node (lf 819750800901554310) (lf 1144037459110920232) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6510223437) (lf 882790748645785614) (lf 6510223437) (lf 6510223437)) (node (lf 14093884496544902398014) (lf 114355115524152) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 954858784151683107)) (node (node (lf 64325255864357) (lf 810743595673223214) (lf 64325255864357) (lf 64325255864357)) (node (lf 1810587) (lf 17181925432) (lf 1810587) (lf 1810587)) (lf 3178789) (lf 1144021520621748288)))) (node (node (node (node (lf 1138823) (lf 1135019264605519939) (lf 1138823) (lf 1138823)) (node (lf 65424767508519) (lf 95662746697774) (lf 65424767508519) (lf 65424767508519)) (node (lf 1024093) (lf 1130534361642156102) (lf 1024093) (lf 1024093)) (lf 3350935)) (node (node (lf 112711552835723) (lf 9297942726354516951070) (lf 112711552835723) (lf 112711552835723)) (node (lf 17114341567) (lf 9371954895824997842998) (lf 17114341567) (lf 17114341567)) (node (lf 7315742795) (lf 1153051256106614792) (lf 7315742795) (lf 7315742795)) (lf 3228023)) (node (node (lf 1237129) (lf 1135002771930857512) (lf 1237129) (lf 1237129)) (node (lf 59928820162629) (lf 9372081014206750490710) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104664576181) (lf 140747421188116) (lf 139104664576181) (lf 139104664576181)) (lf 13086867496)) (node (node (lf 59926403964941) (lf 7084369473998944649260) (lf 59926403964941) (lf 59926403964941)) (node (lf 102762974726248130400632900) (lf 140754333892628) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17249050849) (lf 1153055658313941062) (lf 17249050849) (lf 17249050849)) (lf 1144013269854748707))) (node (node (node (lf 4630618117) (lf 1008922871206674499) (lf 4630618117) (lf 4630618117)) (node (lf 1007677) (lf 9298113871936450363438) (lf 1007677) (lf 1007677)) (node (lf 8523604047) (lf 1071986464089030764) (lf 8523604047) (lf 8523604047)) (lf 3293511)) (node (node (lf 95667109314694) (lf 864777995108745246) (lf 95667109314694) (lf 95667109314694)) (node (lf 1630403) (lf 963875879145553984) (lf 1630403) (lf 1630403)) (node (lf 15906726061) (lf 7674584201973245181964) (lf 15906726061) (lf 15906726061)) (lf 3441023)) (node (node (lf 8191210140077751713934) (lf 918839882200645672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 121509793800333) (lf 137997836812296) (lf 121509793800333) (lf 121509793800333)) (node (lf 17114783959) (lf 7305793448880598712356) (lf 17114783959) (lf 17114783959)) (lf 878307491996762156)) (node (node (lf 61026049810471) (lf 94563235069996) (lf 61026049810471) (lf 61026049810471)) (node (lf 65426781003799) (lf 137999715860516) (lf 65426781003799) (lf 65426781003799)) (lf 3449251) (lf 1135007172595253302))) (node (node (node (lf 4764803079) (lf 1144052856904466556) (lf 4764803079) (lf 4764803079)) (node (lf 2056363) (lf 7822284277342989189172) (lf 2056363) (lf 2056363)) (node (lf 1585320401323098192) (lf 7674485120582419595272) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277145)) (node (node (lf 14161207443) (lf 954849988058923038) (lf 14161207443) (lf 14161207443)) (node (lf 43435608825863) (lf 963882476215304264) (lf 43435608825863) (lf 43435608825863)) (node (lf 16040943791) (lf 7674521152677973508110) (lf 16040943791) (lf 16040943791)) (lf 86866250981406)) (node (node (lf 88255274414891845003001860) (lf 1144026463994478632) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 100948774286038799349235726) (lf 936833944040112140) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2056427) (lf 1153029267886997542) (lf 2056427) (lf 2056427)) (lf 1144021519279570988)) (node (node (lf 3691421747) (lf 9298113870836938735660) (lf 3691421747) (lf 3691421747)) (node (lf 48934106603593) (lf 1071947981182058534) (lf 48934106603593) (lf 48934106603593)) (lf 3375389) (lf 963875884313002048))) (node (node (node (lf 1122313) (lf 7527046288075924013086) (lf 1122313) (lf 1122313)) (node (lf 12685058221) (lf 7527136373262611120182) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 891787497708126216) (lf 1990851) (lf 1990851)) (lf 3195235)) (node (node (lf 10256632915856606773254) (lf 918828887084204072) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 44535120437257) (lf 8265096220299510841420) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852679251) (lf 882783598196326414) (lf 7852679251) (lf 7852679251)) (lf 1135014319085289502)) (node (node (lf 3825541159) (lf 7084333445201925619756) (lf 3825541159) (lf 3825541159)) (node (lf 1728595) (lf 936833944174329870) (lf 1728595) (lf 1728595)) (node (lf 9445881521099734106302) (lf 140753461166136) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1135002774548742190)) (node (node (lf 93091568025198314593337364) (lf 7084369475098456277038) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826971) (lf 1130517868833275972) (lf 1826971) (lf 1826971)) (lf 3326245) (lf 13086867528)))) (node (node (node (node (lf 1204363) (lf 116553870327875) (lf 1204363) (lf 1204363)) (node (lf 135801968320663) (lf 1144009971320029230) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832804045) (lf 140754334302278) (lf 14832804045) (lf 14832804045)) (lf 3522881)) (node (node (lf 112161729912970) (lf 810734799580200990) (lf 112161729912970) (lf 112161729912970)) (node (lf 12819226783) (lf 954868679756546112) (lf 12819226783) (lf 12819226783)) (node (lf 15906726091) (lf 5534662810227242549260) (lf 15906726091) (lf 15906726091)) (lf 3187075)) (node (node (lf 1269907) (lf 918833285130780712) (lf 1269907) (lf 1269907)) (node (lf 100344237589254090412032012) (lf 1130481580922486792) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104664330421) (lf 738672808166719510) (lf 139104664330421) (lf 139104664330421)) (lf 123151745310760)) (node (node (lf 59926403915789) (lf 8264961094718503436332) (lf 59926403915789) (lf 59926403915789)) (node (lf 1098999269653364932) (lf 137998776074262) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2105537) (lf 1153055658985029712) (lf 2105537) (lf 2105537)) (lf 864791188510081078))) (node (node (node (lf 10000343173) (lf 1144030862041055299) (lf 10000343173) (lf 10000343173)) (node (lf 1548467) (lf 9371909855430677545006) (lf 1548467) (lf 1548467)) (node (lf 17114603743) (lf 140754334629998) (lf 17114603743) (lf 17114603743)) (lf 3244363)) (node (node (lf 1006739465) (lf 9371810767442782191646) (lf 1006739465) (lf 1006739465)) (node (lf 46734412161093) (lf 7896161332227578953792) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980484269) (lf 7674728317161321299980) (lf 16980484269) (lf 16980484269)) (lf 107214463729699)) (node (node (lf 15033958558) (lf 1008911876090232872) (lf 15033958558) (lf 15033958558)) (node (lf 8707800064226900869260) (lf 140747891343368) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 140204310192311) (lf 7674737337554715590692) (lf 140204310192311) (lf 140204310192311)) (lf 918828887084392492)) (node (node (lf 1071952929991475342) (lf 918828887218683948) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215151126) (lf 1130537657895387172) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3383707) (lf 105557948653632))) (node (node (node (lf 4765048839) (lf 864777994169024542) (lf 4765048839) (lf 4765048839)) (node (lf 4362575917) (lf 9371810779537410097204) (lf 4362575917) (lf 4362575917)) (node (lf 17248821469) (lf 7674521149379438624776) (lf 17248821469) (lf 17248821469)) (lf 3440987)) (node (node (lf 5704425491) (lf 8265096195010743402526) (lf 5704425491) (lf 5704425491)) (node (lf 98531217821732469624815622) (lf 117653516173384) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958125) (lf 7231862345302922264590) (lf 1958125) (lf 1958125)) (lf 918841536971112478)) (node (node (lf 1368103) (lf 139646433083432) (lf 1368103) (lf 1368103)) (node (lf 1712209) (lf 1071941932861472780) (lf 1712209) (lf 1712209)) (node (lf 114852565098911132447113276) (lf 140748629147686) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 864786796906020910)) (node (node (lf 16308936883) (lf 9371909854331165917228) (lf 16308936883) (lf 16308936883)) (node (lf 778333) (lf 138001863180344) (lf 778333) (lf 778333)) (lf 3490077) (lf 1008911876090257472))) (node (node (node (lf 1006739467) (lf 8264916051025648255006) (lf 1006739467) (lf 1006739467)) (node (lf 4362592311) (lf 9298023804341949300790) (lf 4362592311) (lf 4362592311)) (node (lf 7315693637) (lf 7674728314962298044424) (lf 7315693637) (lf 7315693637)) (lf 3178861)) (node (node (lf 10671546515) (lf 1008900880973791272) (lf 10671546515) (lf 10671546515)) (node (lf 12101460473106039095304) (lf 9371909871923351961676) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9224480056519836713138) (lf 1153030365788028942) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 94568939094056)) (node (node (lf 2751766537) (lf 7895990184446622285868) (lf 2751766537) (lf 2751766537)) (node (lf 14295916691) (lf 1130534357884059662) (lf 14295916691) (lf 14295916691)) (node (lf 17249067261) (lf 1153030369411907652) (lf 17249067261) (lf 17249067261)) (lf 864790095440904244)) (node (node (lf 134702322573461) (lf 8264961095818015064110) (lf 134702322573461) (lf 134702322573461)) (node (lf 2056395) (lf 1130533261996294212) (lf 2056395) (lf 2056395)) (lf 3309863) (lf 123158389325896))))))
set_option maxRecDepth 524288 in
private def p22262 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16962d286308c971a9c3254653855e194a06bce270806035c1c342c5855a0b120b2c14302c9194e1d882de878f050c72d433787ca194c34e865e85cb01b417342e380e60b9a016c02d056e0cdc1718c6680e30adc03883c705c90cde0168d1d00da0cda33bc4d308e21a2435086769a67016c7254d2f883e0e8a171c06705c534766ff802c8c2310b4706402d9a6600b46338d471a72019469780631a3a184469f4d49892a134a016cd3f005a0bcc6a34d399a7e00b46a382eb1a720bcc6338ce3808601f22fcc17b0923085c2fc84908d171a64345447f833a11fc18e8bb2996f086c1dc8e491cc918460bb849300be0ec47258e52891f1acc308823a805b00b4247806d19c6019c65b448f891e00b2684c0d3072200e40714cb7818a319a247cd3f091e019403180511a5e124c6998d1d055e3942346c3b10d191756245835305b9123e6338d331a7e17540378d2f02f6351c2478d4b1a9117566338d331a7e014468e8d4707621a342ea8d2e8d1b0abc34645d58baa319a346c17b0926397c2e845d580d60cda2e8c2151cc900b66ff802d18ce34fc65b805d00fa004c021803f1a7234242e88d471a5e0ec40b682130ba919660a58e44875314ec11343a5874a0fa41d4448f80be123a2eac0d3072203ec1ee85d50c2e19622e8cd33042a124c02e82af1a8e0ec416f86350d1a174407d80d31ca539b629d83ce9cbf035416f4e51842a351c1d882df0c6e199c2ff81771cc932de08b8d1c8b9f1a7c2e7452f843214ba5dac2b51ced123e24780d5092100b6737802c8923050c248402d805a37fc69f402d9a96352469980c9196e03146718057005a39446978e6d0c6d2ece24a84b08c5f034c07d43d1826202d219bc0c519c5035672f8636805b052c02b8bb5176603140648ce3196e021c728862f0d3e170473d802b006200b469c8d09056a39d40148337065a0354201813507a139ee02b807a9ca30abc7288d1d026238d273cc2b71cef012419c82cc9ceb01140628e3b19c514c6298847a9ce71a8433b84709ce3052c0b64e6f830634ca718c14300aa12462488e309cdb085c33385ff1cc939ae2ec85e49cd3063c12c4e6780623962732c14309260592731c1af0179123e157848f075e0b7a730c04d0235352e2a38d4a9cbf199c2ff4e5d87e60cea72dc1b302c539661568483071e0b121e8c0c51c6a338a1e7c3cf07e20f4272bc0731bfd39561bd83cc9ca7046468442cf856a0b3a723ce470c69394624783b905bd393e03d85c38cce170a114c06705c9089e11382470451393626e85870af10b8615b82e09c97050c069821502ca392607d85fd8bfa391e34685d0842301b4171420f842208fc1074e4580e605b2721c109088a0f3212fc25f14ba09b44c3425f84c6097412f89929c830fb41f3829d0af115de29c85769c7f021c04d46b7853208820aac141006a067c0aa460b852637ea10ec21d0d6e1a743054e3d834e06b40c4809c9c77021c04e4e398242027271bc37d09fd38d604380b49c6705340c480289c63085c0b24e2f803611ea716c49305bb0abc16e46938d1a1a4a5f5c14b08f52e4e317869f0b81007e00c801e8d4b2fac0f68b928c9b1a7432645b58d4a16d4335845085870ab41614e2b8d3e18ba714c14102a9389e2aa84fb080538960a1805b042a058c2fcc2330bf21a7c3064e238a3e1592710c30108120c7a70fc109088a04da051c447054615ea04fc09f001e028a70ec553088614fc2bc4e1b851602b40974e1984da12bc2ae43278cde19c430e432186420f841934e17852e15ea1dfc3bf1c2b16dc2f34e1388a238461c981268acf108c2b344f98aa2159427c847a8b4f0e0c013801905c60f2a2d2c00b0b4e1692707c5530a6215e41f884fe9c1b114c2b885cd8d6219a22bbc29d0aed16be2d785cc9c17112409f401f803e02d2704c41f0681195e2f8860e8b5716ac32b83dc8afb154c2be4e07856a052402780289c0b0dec2014b7d96fe2df4201462b809e0b322fbc6670c5517c635085f08b6716cc2fb408982420222701c68d0cad37fe15b82e28bc737fc2f14e01898a070235cc3570bd316e42f445bf8b7e178a324c6b90c91191e3238dff8d6619a26fec0e701d600a26fdc187038137e620f83a085cf0adc173416f829605ba6fbc6b30c8d172e34685ca8d031a643404df588360cf26f9c5510acd37c633486518d6619426f7c5d90cd516e62dc86488b7f16fc6f6c66908a537ae6df866a8b6f16dc3294de98c56199c2fa465584e6376a312c3dd0c4a1a8432a4de78c121a742ed45778aa615da6f2c11d024202d2354c6090d3a1aa26f1c187037937862dd86ac9bbf022c2538dda9bbb05340a782589bb7061c0d54dd9848206f26ebc55104f6130c2b446758a9a19d26eac06100fa003c05a4dd38c36176635385d89ba309dc0d24dcf85720aec2014dcd81b614041d14dcb83b637260c3827704b1371e20b81269b8b36fc30d4dc3850209fc4fc4675882e156a30fc5ef01771a7c2fc40b98172005c05d45bd8b7a187a2d1c5a30cea11c235cc6910d7137061bd83a29b7f1a9c3524dbd8d66178a6ddc6bb0bd719c42f546b18d661ac26dcc08b035536de13b81a69b6b1ac435986188b7716ec2ef4db38856114a6d8c40d04c2049a6d7c42f050604b222bc3090675115622b83df08a936b625282550805) (ReplayFast.packedGroup 6 0x13a46024ecd9d9a0674767c0930e813b360ad8b489d97047c090872d0e5600a2764c19b16913b1e0208b1b1d8b048408e80c5016a2d0a761cde51685188621082790c413b0604a81289d7f12d423d4ebd85760adc1e54ebb8aae128625084029d7305340a581ba9d6f10b42a7840d0c093ad615a82b906753a162048e849d6712cc23d45178a2e11ea758c429085a2b2a757c4bd06853ab62068e9a9d57103474d8ea99bde1142753c36908563a962068ea39d363a866f784529d3f04bc74ec5e308a13a6e13580910251070e29b84430af106fe0e18249037d3a6625e833a9d2f0de43094e958b1a3a4e26c82a10af5166e20e859a9d2309d46f94e8f851e10ec2b84e2381b6388a2cdc59b1be538060528e009d1b14e42bc4e8b8a9e1534578465b8826196a354c50b0d513a262c38e8789b215da742c30106453a0e2c98e818a36159273fc4c50ae139f60b386b69cf712dc23d4e778a0219d273ac2850add39be134850b0ab538de13d8e369ccb061c15081c09cbf0af41cf4e5b8372089a729c1db041939461f983409c970e8c1fc83409c9303b41d146a984d21aa42ad4e37883a38da723c4d9054206f403581c09c8b1ac42b840d986fe0362327c5e10c9d38de2cb8e1c9c5b09bc20b84a70ab9389e1bd83ca9c4714041064e2181b6083a70fc06b0051387625f8df29c371ab430b844c9c3317a41ac4e17851e15bc6dd812e9c2713442b84e0d9cd6049a354c6a903ed37a62b8864906b1375e12781a69b9709240d34dad852607026a6c5290add352e18f86450bb92e4e291856e861f0c3c20146ab8d561914191462581e2148c11242c58b720d5a02ac05505e6124c03d8b9305bd00e61c880390c4a0b126a1c04102b533960be8ce48caf12140f78656837301ac0dc4d3b809e1a82103c04b040e057269bc04f059d34ce007830e87a301a41e8439d809a0e72318c0490c611236322863c878f12341e3448583de12140ab4d2181da083268fc3090949346e0ed82248caf195c1194ce5806a06647144ce1807207b40ab416580b608540b24cdf87ce0f3266ec2771bb5040e08180d899b7010403286a099a70ec417782de99a301040d44cb9890e38a46f482c48d4339c40b5815d0c02056a31ac249035516ae32983b10b5618d22d2c0d300fe00cc15785a50ca50d16033807c867f0cfc1f583448c73124c02f81b3069218e20dcc1b902d51a7e34f83b10d4103de06980f68ca701743294cb78cd2114265ac291055132c622886050cd52b7e0c7847a8d3b1a7468d4ad782ee1742359c41d0ac11a9e30985d68cfb10641d0467b8362058a317c0430599058605d8160863308a433e8319007a045c33d8cd319ca33841d8805d023233443378cdd19b60854249862f1c8e0b7a350c3b91a991a7e68f83af1a411a461d88d328cfb00b4348867b818e00b2337c06500f90c6633e8117005a19bc33d8ca119be334c6728319045233841d88ad7023233441c88ae5083e0e841fc833c8d3b0ec41d98d428cdf08a4337467d822e19ec6698ce5045233841d8811919a2337433e8cdb0d33124c0bb8d328cfb0194671467b845219f408b802d0d320d2c33d469995be19ec0618cb1076232e21cec39d059d19f6016867d0d2308a467082ef19c919f634880670cf91a46173867c8d1b111c09b466381a6198a33ec02d0cf60bbc0618cb88cf7030c65a46798616022231cc6391a7d19c614c82228c7318e410f81628cdf19bc6a082e91a7519be17a82ef1a6d002e2e5800a8ccf1a2c2694665881a384a06bcdcf01ad17e602a85f88cc7017c65b466180be1a3232ec5571b5918c615a86308ba3017c2e8465b8a9a3862310c5511c45157e1b18e2082a715342af41418282054a0abc14102ad0b0615682c0858f0ab416341618286058216fc2af05bd058e0a181628ae7153c2b9456f8a9e15ba2b6c54f0ad9156e2a6855a8abb15342ae45718a9e15c22f6c6210bd9178631085e08c0f19c430346178ce219ba2d4c6170b5116c630b85b08bab199c2ea45ad8cce16b231bc6670c6d174e33385d28c8b1a44322463b8d2218ea2e4c6910b91182634e86088c0b1a9c302423b8d4e08ea321c6a70c85184e3598612860f1a6418341d98d4207620c2c6a10309180e34f86028b431a7c2d044718cfa11c2320c67b08e118fe33c847087cb19941f2463d8cc20f92309c65b07c9181e33183e48c0b19741f243078c7e0c1a301c63d060d175632083068477184c11d41d98c0e07620c2c603030916a63028184801716a400545a18b42002a2d6c5ad001516c62d8800a80b301642ea4d4780be3992114c2b70451084615b82108903155471b41558902055269fc05f1c5934e608e8e1e8acf15442b34d1d8872386a633c5531c2d036608f80d889ff155427f45758aa615d22bcc5530af115ee2a9857a82d7052c0b54169829605a2187c2b9061d05760a4815c82b705240ad42d1856a0b42252c557094915962a885648ac715442b145618aa215820f3c14f03cd0e1e15d8386826f047409b45698aa215a233ac26f0ce90b3615a82cc85970ad4165416d80de05b2344c29d1c39028e2a980a282df01cc0b7462b856a18aa32fc4231bad18c619882cc835b03fc01441a9835209040d6461580ce37fa300c2991b95177e2ef823b0ce2185210fc6170c0105b60a5821f02d9)) (q (ReplayFast.packedGroup 6 0x16942e08e2b03450cce0068b3b008a0cca2fac0c516d916962d28e4f0be92ca60628b72964f137c0184b21801a2cec02484ed16420bb417b8c0a96432fc41788bf495cb00346ff4a8d8062033c5a845a5890e33821fec0c516dd0cce0628b64866300346f241a396d201645de40cb8062032c1288163808e058a065c0cb167e05fc2758bc282c7068c0ad40cb822e046405e80cb0cde05dc0be8bad02b6068c12840cb8cde2f245ce805b02862fa45c583f707fa01f4030806716da0f2c5f083b10926032c5ab8bb517ca2d3c17785a481972fa45c583ef07fa0e845ee839105d62b9205ec00d007a2cea02ac3331c7100c60188bfd019630941988250806302f4018806b00ca2dec0628b38806302f40b18b3900622a345ea8b39182601546164a8d82c62ce405e806d151901560bc8055174e01a4546416397aa058c05e825507ee092c1fe806100ce018c5bd81bb18262e9c61683cb03620ec450d416382c62ce417c8c2c82c702f4033816318250cc602483311c712c6e12a82430242027404f8047034d02f605e8b391bca2a360628b7a817b02f4200c03d00f9032e54680cb16b60d7c12a8243034e10041f78121013e026c024833a951b032c5ad835f0802047c1f78121008e2a3458d80c716f52c6e03080cf16712a36703833b1c71032e54680cb16712a360618b7b0116018405e499d887604ba4bcc41704de1572039c07302d51a6620b855c8cc31784357855c879305dc10a89068017002c07142df8a6e0f22128c69904a203040628b1a84a31a6459d825116362d0c036806b00d22d545a68b47169e2d64179866080ab0ec402a42518d32032458e869901922cd40648699167601b4596806b00d20fdc1fe83cb01921a6459083b1164a124c0668b311676014412a8243049609445938221042a2b5c2ff8091012618dc4ce8a8d05be06ac175832f16511a6659d806300ca019c0308b6712f22ddc1d88119168a03045b68b6b0d322d925a2cb4f169a1a645a24b7796ee2d525b3cb4701822d9a4bcc97916b12dde0608b7296af010c3a04b3b96762d5a5b0c09311ed2d7e2bf856496af2d5c6f28b5f018e2d0a5afc0cd16af2d5c0608de516ed2d462758c269693143c27f4b3f89d62cfa59dc4ed017925e60608b7889c32cec2708b3e8ed312745f54741865e0b3233dc057030201ea0b1c2eb185902f605e8b5b018237945bd40bd82c6090c12a81ab017a19ec3b483fd07de010c01f83a108020d0c0208741033a2d2418e89c116a22e444bc8dff171d2d46121825101c208244c54b498086139c0668bf492f310041f782bd05d60d0c4da476982c602f433d824304aa06ac3a08de501822c723a0c40107de2c6c0218041007e0d0c5be84e71cc62d145a883ef07fa2d641d08391138119ee0648ec485871a142fb82c2817b095412580bd1bca07022f9c6370d1d17be2178e9e817b02f42f98121023a03042f780b3163917be06480bd8be6090c12a81ab02c602f42f78b7d16922c6c0bf824304aa06ac33d45f3848609540d58163017a17bc5be85f3169219ec0b8816b169919ee33d8b43036a23b22f9c3ef0802058c0218343048609540d580bd0bde2df4090811d0e821da40aa85f30d0211fc06080b316dd1da602187688e83010c3a0876997620c744bc81b302d62eb23a0c04302e21d0418e816b17991d060e589788bdf2df420083ef16be2ef43a08b3b00860d0c600831d11ee05c42f7474181922d7a2f7c16b17ad02f61f784010242047c703834302c60104121825503563b1c090811d033a17bc18e897902d602f43b445ef81922ca20b1c24304aa06ac0ad8163048609540d5811f049604842f78b7d0e822ee40de814b00520ad461b8e63012613bc5b04c3781262d6a5dccb7d024204747658bb9186e06d40598b7a97733b2c090811d017a047c0908769029600a415a8e2896fb2df47648b5a8bdf058c12182550356100408f824b07de04841a182b50052052c0de867b0ed23b2c5be85ef16b52df60cc819d17711da63b481b503622f5a3b4c40107ee0fbc1fe8b6b03662df233dc121023a02f22f7cb4d16862d240d8819b1d95058e0b1824304aa06ac7668401023e0fbc09085ef033606745a481491c0e00a41a182b716aa19ec7318b5710120d2c761467b833a048408f819b1692381c1f7840106862d3412a824b1bca06ec5a1867b036212bc3b4467b969a0954121824b07de06ec5a181b109d237cc3bd45ef848609540d58ecd02c617bc1f784010686379433d4ecf85060a9a3a0c11f02421cf43a080289cc7398c18d831716a1398e5ab831d17e919ee12a811f0496048408e81bb1d9638a401487430d8a19ec39e4e29823a1d143a086c70cf702b45b7831d168517be1218255035610041f782cd0682048408f82b50052047436287430496379475c8ecb09d202b45c041638802047c1f7812102c600a42f78bfd059a139c1a045ef848609540d5814917722d6c0cc840107de0af41a180930e79058e121825503563b345ea8b5b0242047415a82b717fa304c01b849300be056c5dc8199090e05c471485ef017619ec0b18e6316f53b36200811f07de04840a58029056a0d0c7668b5b1d9e056c5dc4ecf83323b3a766c3ef08020ad41a18ecd07de100415a834303361d047688b51062e139c5ab4ed1856a0c7418d8bf5056a) (q (ReplayFast.packedGroup 6 0x4fc77b80811dfe1f743f08ef909ae059c77844d7823a3bdc04087dd0fc23be40c384d718013bfe77b813f01023bdc3f087dd1df2378c08e84d69de33bc476ac5551da93b961478ee49dfb076c1104a9184de2a4277dc6af02a501ee03d81a49df302045f48ef784ee3bb2742c5d909c102fe05f8cba84b310d41478b4701e63a120fdc1fb04b134c66aa8c73030234c277ac1db0a72088a779c03d03493bc6300811f024200ac1288029094e026458d4eeb81022b3413b8eeb1ddf0a4c776c59f05513b960c381bb1bc602942628ee513393bae4b681cb14813ba60dd8c0f80ca39c226bc4d7181e2dda773c58f0551303e2aa8c0e9dcb36ec7474ee38a721ef2770c3930ab53b7e1c78d669b930a7c6e44edd8a7604441124edb88260c6c2ae4e4b883e392a76cc2630ab502065f88ecd01013b5e73584989dab155c23d4ed38a3a03b410740818102074c4b64ed18a4613142b940bf817e31ea766c5911d9939062bf85391c821592766c4bf0c710cc605184d506613b2e73583fc9d93373c27c4ec79cd62f0a762c4bd0acd3b0e13083fc9c2710dc7094ec1853e04fa757c28317853a166dd812c9cef2d3c312812c9cdf34dc733c3e907f20d0a731c131023502060408bf09827053c6094e0185422df626c8c00966b1364051408196fa2f240e9828504c6020414c81db030e398c35a85e5166a21a45c9ce8f1c02267259ac299020e2e4c4ae4a91882e399a040c285035e098c49880811cc60a9c35a85e5168e259c548886908762cd2548c285053e042454884370ade15c429184c5079e19646f14b93844a10dc5c94e678aba37842704e639b7e176420b84e10aba022c2538cdc9a770f9c7284b7d96fa2f2469d8ce189b233825eec5570316096246cc8d91339126621d8bdc835b04140d641d58bc21abc73b4081882e09dc0c9861b03aa17646df84e107fa19d42ae808108fa126272dc06100f9393e0ef8513041939262c3857681ff03fc06c45a98116382224cc4990b521a1c25841d58c3618642a68b4d03aa123a723c28b025d047e08f81dd1b9138e620b826f1c46049a61bc0b1186d302e6ae8d29042a35c24d7cc0b135d38be053828b176938a61fe8e239bc219d270fc1cb141d3866052832a9c2f0ff45124e0782b238ea6ecc06f02d535366df8e769a932d641d24d3b83b613641508553030e37247328e471bc9338615081871801334e24e81a69973022c2704a91952208bc4ae4adf849e090412a8ade986f02bc0144c2d83be13fa612c20b041a012c0ad4c1383ba00a2607c2771b9237740ef847a8cc309b420b8661171d302e0e7893e980306f45fe81c095bf377456f825897fb01ac7384bf183a6074447f4be9941e072c49f4be580ae11ec01180b697c3077c12c4bdd814e04ba5ebc2591bba28b60c5847a91b3236451680a911292f561fe895291b3029c05588d8979b0c04055836508620d625e4c1d3039a245227ec4fd08f52f0e0548439025d2ef60c58d1e977316f41534bb5886a04ba5d8c5d907f9136e26d8d1e975b0a6c12c4ba781e610d40964b9d81da0e925c8c53516ed2e3e20b8e9a9717076c083822496fb074c4b74b7b8a6a11ea5bcc187034d2dde26b847a8c23153c3084ae585262b9206ac49301a919ee179867a96e70d8c7424b6f88463aba5b6c43b1c2d2dae02e8cd296d300ec65c41d9828e07622d4c1450b5106160a28184860f0ac418345d585621752301c2b10c052d561358b54969f10ec5a74b4785122d1a31cc2790c71138613784e096cf019c2004b65881e39ba5adc2f91ccd0d4e1a9848b036a35225acc04f02b5166e13a859a96ab10547604b5188761a8c6de86b1025e06d47474b4f851e15ba5a6c26f082e17646df81271c4619d25a3c4331a992d1629a8ebe968710fc14e8578967f106c1b984629677104474d4b39887636f43588b35825a08642b743fd882a0ff2596c42d08a12ca628e83a2964f10a42068450964b13642c380a2877f0efc0964b21847a069a03fc447054615f40838e5b0655002e03f803300152b966ec82a8951b11442e6c5cd0add1ef622382a30af11a3628e8e488ca7041c14d82208c73146c2b145a5837a07040438e1e89c3105c094433385460a5c1508a05116616945518a9d1a3a17942ec8333080a106c20e84e086670a5c15188b30542281454e8d1d0bca17642d28aa3087e1634199846306e62a6c0e48415134a04a471b826f15490cce04583328beb13040d54333852e0a845028249047a07244d28333035517060498a9a8b4b0a8c14b8e0a8987130c2b344e1954a2a6c13783fd812604a219ac1cb14090cce3de87c1096e161c198853111662a742608a9b06020d940548333087e04fa199c4390af215d413e84c51c3204ba198c2a3088e14c42bc432b85461a320b2c32b066a100a06ac65301aa0592065c0651a7502f636c80a90fed015628c8564806301a4089402b805602f40188b3100aa031c58e403189da00c202ac251006237940068055005602f46f2806d165a2cd40358b25019600c459882ef0c7213820d1c1a3181e302c17a8bf08347068c5fc82ef17e9068e17582e9184102f612880bd0062048404d807b89820272015c02b0062094402a8a8c80af0074717402b801a2cec02380490056032c0188ae5164e2c841988b2900ae17d419983fd00f6) (ReplayFast.packedGroup 6 0x7941c24fc784aa00ac25382430355169678285a49f470a244fb4c7584c231d25a8c28116a139162168e4508a13bc64a1892b04b2217a736c26d0ab535260878e6c961f03b428e8d491da52bae1358fa295cf2c3c57583d515cd2c3e1ec83db161d35466a887fd07aa1fea6a8c3d907b620d263acef10251040e072810298db31b46a8817918e931b60c18c6c9f8b10b4217842911d13de60538f789f87378432d4fc18bb2138404582770356093c5a64db9969a13841278db89c8f029c7234c4b818a03040638c4a9f7f033c0668c449f7b005c006809a9f7728dc1ea8a3c9f7310bc2eb85d91b7a3ede3358fb5825e031c2294fb3851e18427d8cfb118b203246554191832212927c2cf851f66033c62c4fb39f0a34027d8c0c1018a31327d7c3f907d60e8a7c3cf870d753eb62e684529c8b39143344fab839226ca7d4c42d1ce93e9e55383db15893dee0a48f7a9c0f09dc0d38e0703553e9614286109f4709bc4d84dd7813a05646eb804482270dfc0894bad823a2eb27d0c5bf13393e7e02482ce9f3b09840944f7b829a069a42ccf7b03a62162081c38302053dd61b88f749f37024c5594f999bd6156a7cbc6ff03a21c32546c42d151924d60e881cd0e5507765d387d6820707740814335926a074c19a49359216073449a4bd784ee2f5a7cac703038e1bfa7c9c04100f93e462f1812c9d3b10bc74e812c9f1f010472d48739f0221ca7c6c10907953bf6034806b1df921660e888589f1707245064f8391da3e0a7c4c37115b13e1e30b84529f0b03140638c8a90e721cc0e488889f073e0c0e581c911e53e0e4bb81cf12113e060e881cd10dd3dfe21782831efb114c2f1812e9ef7217c0e788729ef30a2c2f74f7786e20dbc50a4f7586de25127b9c40b0812101c57c4e9f885e0a0c74f48ed83a207340e988ec9ee310a41dd4f6f9e4e3db67358ba69eb3006400680ee9e7b144423d4f3b88423cf234cc26f0bb236fc270869901163d62085c10b02ce089a526ca4d1262249c115893e817f02fc678400f801e3cea7b5c00f001a02d227ecdcf09fa100a794c43701563ca27b4c421073d3d9e28e8d20843b03cc10e40fd851203f224cc28d09313d962228e549e630a647984ed784ea0a4476b41f783ae07da7b1c27500a9197675d865c9ec3098c2ae4f478a6639ea54bc287051e2a5a794c4d11e8d054e1348152898709ec2614ecb9d962f0a75cc02100363ae26e3cf291b8d07de13381f71e4d02ce010801b0165087e10f86869ebf14dc72a4f5d813a06927adc27305513d6625381a88a7f14fc72a4f57897e3c6a797c29304e63cba1c2c38509fd3d5635e85709de73bcc06680cf189d3d4e6818f51818a323a779cccd0192323a5c9cdbd0d622e4a07ec4331de503e6253850102a5001607e800501f13d3e28c865e9e73371c33a80db1e713d3633a85231e593d2e7938de116c91af613786bc9e93378470b46bd8d6a1af45dcca7d1771015621080549e8f0c041b2835883ef03840fb4f45807a02727a1c2b505723c2c5b74f3f9e7e15ca7a0c5190a953cfe26281c49e7b14642b04ee38afe3b8a79dc00d016d044614d81109e7314046e04a7d84de29f210ec2890a5208745a3407f8a7201fa79bc16703753c660c38f191bb53cd60f184818a221202799ce6b13393cc66de86b11cee093c5c94f2f830e377c35a85e5172501ce29d810f075201cc1e74f2d8a02152a795c04102353ca60f986749e4f099c20880e1024d1aa620b80e10d513c9630d8f2384fe0a9a6efc26f082e17646df8dde97270a3c5c94ba7850e2e9a6efc4e11bbe1572790c4c518013c7e2ec81269e3b013c0ae41f58bb618240fa4a7d8bb236fc6e381f10ce9293678e8a4d046229f278ec22d045e296a6f3c293055107de6f381f69df3105c1378ef909c13c6e0d58f19834e3c5e023815c9e2b0084009809c9e27197402b4f1185760ad41cf4045808e01141044b358b022cd2787ce6b16a93c36106804b041504d609a8dcf186d3c2e011801501352ce61448b390bad3c2621d828f025915a613c851f084215a2783ce6b16752676147899c874f107c1a183f9074d38862808e209e0b05340a581bc9d7302d475c4ef38a5215ca734c51308f5135e2ab8e6880df3c0403781ba81033bcc26b8081135d3c0e1438bc29de709c47778ef297c315545f04f019ce206ea5afc2790a362d7a702c41f1c093b762ec8e9a90270a6c76e480f901e204c0144e7788760a3c6de86b11ced3a3614e8e8c975b076c5d64eff8d7615ca779c4d71de537166e286749df714047114111888a044409b4e239c462e3a773c2971dcd3be62f08efa9def175c1468dbd09313bce77981c9039623fa779c915039e26025bcc4bf16f13bc66e982a6877f0de421a83be9bd310dc6f44e7d80c201940dd4be9821639f25e4cbc917d1372e6e582a89dd70a4c76bc59905513b0613b81591de5387e2c282a889af3b3426b45f58126049226bc4d70bea0a4c7604e1784de0ff2636c17718d917d604084d70bea0a5c49f808109ae17d414b8e1e91b308240eac1d511b117d604085f517d1236606d87e184de371a2fac4d71dd609dc14a827d049217d40e5886912de3b5c3f045f5948622542fa85d71b7a23625eac3810a66144c61645f584de13842fa8e168fc309bc2708bd50beb022c2fa44d79dee)))) (q (q (ReplayFast.packedGroup 6 0x151c0008015001a004c01a804d008602ec7ea816b1ce2034c5bd84ed09ce063c68f84a51f5e0b2a05dc5470076000401a804d00861514027820f0092003402980fb09da06a46ff80bf0176326c64b81ef033623ba05dc14105e602ea07dc0d300e2046a069c0d301f636441788d9a81f70bcc17d8d8e81a7325464782ef191102fe6358d4f05e63512029cd3102f605cc6354035800200342a380351bfe00de01b8d8f1afe0bd46c840358002014c01e84ed008206a42a2803f041e0e94006803b0a8e37fc01a817d017e07b40f78d18817f248c477819b1b0d014e000800d0a8e002c07d8dff02ad00062a3800100a602fc2a2803b01a603ec0ab8211018a050a0abcd7f05f236420a1cd0505f233e207dc4e70076151c6448211193231740da807118c20b8472b853b18e606fc1e440bf817e320c64a82f5191d02fe05f82fb05f2360a05fcd8505ee366a029c5470a8a00ec00080d300a632546c88211018a3412029c2cd0a8e151401d800101a603ec17d8053065e0ce47794053859e0b3420f803b0a8a151c029863109ce0ca405f81418192332205fc2e11bfe14cc1e183c51e25014e6c780bf00e2395c0c182111a52302c6ae82331a06014c30681b102c103ee2a38c890a8e0b3407d832f1cf23bca07dc54701f608442738c5d018e323a07dc4f10c62084462780c118b9034e00582b5059e0b341c4831101a60bbc1798c9b191e18c43a084e7189e325c64c819d08fa125425886830d0e1a4c2d98ce518d605240ae815b03d209dc28681ab09e628b2069c00b192a0bc46cd863101770324667400b801632541768d8480170bac1798c82800300ec2a285470002002c01b84e705a602ec1758d891b1619bc72d8d57023206fc0bb81b3074a34341c989108177369c6d28157091619bc08b8d5f023234ac0d98d1703e2389201bc0371b0a0ba46cd403785a60bbc7f440359a7a353a005c001007615142a3800b068a35fc6c88d9705ea0e3c7f484e7080201840328cff037e35640d881771fb62442005c0010a8a151c30a8d7f1b22365c664848305ea0e3c01b8fe909da139c6c98d9508fe0c7416386848003000407d82cf007615142a383450cde338c72d8d5919fe365c664805100c6349410a800b1a8602ec01a81730cad002e01d82150286151c664854502ee365c005815d017600d432b400b871207a413b80ed1a42344438580d3001503ee00085470c620d1472d8cff018e363a065c7090e1a08ac38340bb8c2a3512000c03b0a8a151c05d863101f60bbc6158c271b3e02fc0a0802d019635740bb8000828318c40be80018cde338c0318d2918160ec400040fb859a0ce401d85450a8e369c6d1847d01f6353c0f7819b0cde338c6af806302e634ac0a0861f0ba103ee6188c35019605746af81e919c6396c249817700c6341469581b11c4902ee2a380bb01f6333a0abcc31186a05dc0be8d5f19b6353a07dce5b0182341205dc2cd059e15142a382ef022e19bc6718e5b003602ec5ab84e70652094408c841f1a5e37041f883fb06fa13f468f824f049208842bd8540817733340608d02800301746138c2b0466183c30685f10176173c2e880fb1aba000466d8485005902fe0f4815d1fad00ee2a38d730076055c0b680bf18f618546b682ef1ae218c465d8e5b018233c205fc2fb05e635c46b68631017d05b66b9800d008631ec1798dff1ad9055e2a382c118f6055c2a3803b058231ec30a8d6d1ae615146bc816d056a0cdc03282c2866f16ac249848b1aaa35dc0a58c0f172205aa161cd55092616aa160c5470582032465d42c18a8e00ec31880cf1ae102fe03b8211017d05b61c48393059e0134685403b8a8a151c6bc8d731ace3b7c7f1803b18f62d6c3148e030192031465d8cf1010e08446b6816d07a2348a0b6c3b107b9016619b83c08077151c02c8d710076033465d4157822e348a01dc5471fc615146b38d73007a0b046ba8d7902c634d401d8e590c5a16cc31485cb09060b0c0ab81711aaa05b408c8d231a12342a161cd7902c63f6469a42c18a8e01646b88fe30a8a35e46b384831ae63b7c18b82c10c4e18a43408693058612c4235850d03d2119c0ae8d3488cf151c2a28d731dbe35e46b384831fc601646b883170582189c34082c30962119c3118e2b16d205c46aa816d181e348c29d8b6b1fcd0b0e0c9819b1a8634d202ccfe30a8a151c6bc8d67090613b42738d751aee0b0c02c8cba85870c7401b82c308fd016601e8b671cb635b467880590be60d4a7f1c5471ace3f8c6b94fe99b060bac6c74fe7845235b27f2c3d5164d3b7e76f8d789f0f10b47c38e749fc70bac17c8c7b0c2a35b27f0c419073d355e6ac82eb1aad3f7e06d83a49fbb00b464581811add318e63182eb18c936ae1f884629b0f361c6d54fdb82320e922fbcfbd08010b1e2fb82c69fb307cc08c8d0a9f5b10b47d64fd7805a367c0f78d709fab0b8c29d86589fa735cc6a781811929383620b826f1c19372e1398dca9b0f368c1c78d869cbb106c72e84629a7b35141758d3c9fa309d42b14fcf883237027e6c7e11cd604b2690c1db1a413f2e25e8fc8897315fc79d87bd097214c2762c2750b323b127b1c5951ec53f262c88f3a9c27099c093467b851a2a322fac4150be900be017867a95d7098457540ff81ce03fa26dc18f09b50e161468e1283cb) (q (ReplayFast.packedGroup 6 0xaac0d781a306be118419b82eb18350aae0ab82b7056a0d141af846105ba0bac60f41af856e0ae415a82bb035e00dc0eac45d08b2100a0abc2b705720ad415d815706be00dc22f845b068a068c201405d80ba0adc15a830482c3007400a807d02c2021c15b82b503aa0aac182c30518fa0bbc63f430585ea0bac64242ab99160adc15582e9190d0aae15a8c8083ab058404382b7056a0aac0ea866b00ba1154181c2f705e235f202ec2f900b9075604382b50bb236fc0ea84e112f2022c253833f00f21c4a155c08700f21c820eac087056a05b41a5805d1b0105861818161055620e41378027003a005415a8023023207541d2880f0a0238a2181c08700170adc15a84ef00150b5e7e18b54855705841af82b506ea0aac33585d91b7e1f84270867512f2036c0458501094e0e9c38c835f02c20dd4155866b0bb213840458dbf12f2129c3f080db056a19d428083a7010e01e400a801d010e01f42ec8b8f0e9236fc4bc84a70cea1f8415b82b51f821e340ae81f318c631a2155c087082e115422983d9084e10b40ea883505be210211dc3171c2d058e0a28147047505860b0835f010e0e441ed84550cd63d2c3c48dbf12f2129c2ec8b8f1f821d120b0c35f010e0e441ed84550cd617643f08dbf0cea0e3428380df09c200cc4bc866d0c7619a40b08f4b082e1534155842b0c260c04181830502c60e5435f8eab096219fc2d080c905ae0bf21cacdbf12f2129c33a85010bb2138404587e101b6005466e815b041d06e61388eee82c7021c1c883db08563d2c0b1875b06be11543358dbf12f2129c7558fc10e59058e043839107b6058423c847508ee2f9415a80ab19ed05867a5835f02c60584335845503710e467a581b8871f0e2c30943538152267219bcc2108c230c216ec3371869075615a82bb1bf2075416e42df856e0aec16f434b8bb236fc270831d12f10b0e229842705850d0e15b82bb0dde0b7c37e43178126352a18acbb10cd50b7620f8f1085870adc15d8429085610b441282df1061055e161846108ba055a161c2b51b062fdc5fa81ae85830a1415341b981021e4a0d7c45b08be373a0b6c26f0bb236fc76d84e082d70da41b78808828711147c6408782861ffc04383690fed021e0a187ff082e0adc043845508a605ac213842f08521fec36c87fd0212389a043c143056a19a433585d91b7e021c3f084e10cea25e406d8501074a1fec0b1838d17f605b20b1c5d91b7e1f841ca867482870ad415d81af0fe6106c0b1846102861fec1cf81d51bf1050e20d816302ae05846188c35028506be1378015056a008c188809307fa02742f086af0cea14040d787fb0b3a330c0b08cce835f0ad415d8fe082db3d2c3c287ff082e153415a8d8517f235940b683e7037206bc21487fd02123af20dcc59f027d06be09c87c1039a3aac3b2873b0c021c4411787a482db129c04582b9056a0d0c6e787f3084e0c54309416b8712102c0438d510cd6114c213842f1d7a042436c416385720ad475a833d094e022c5484161871e0e4471c4157856a3014604814388b2373a043cdbf0bb20ad433a87e10a02036c1c983a50ff5017615b82b505f60bcc6bd40578a3e3482028c14300a2033c02b405180ae0d7c0b1805102ae095c12282c117e62cbc6a18161182a06ac18b816b182e2b4c02e808682d7139460f416180a20b042758c1e810f0d345ba405780ae0b0402882c280af01441608c0c80a3058402883c30aae15540a4847b002a056c028816100ae05b40b18257048a06ac5f3801d04ae09340c1817716662f4402e81c102d5015e028816109ca30aa028c16d00a213940638b8303722f6c0bb8bee80a3015c0288c3909d630fa028c05700a2033c59e405180a20c5c253805702c2058c0ab8257048a350c569834b16fe06ac02ec0411c75015e1a481570aae15540a487f708f501460288bff09d63022028c16117ee06bc6018349035e300c245816106a62fdc0b1815715a6015c18d868f16a618dc0438d3f05ba2f3c028805d17fa2e8408380b4835f0d4c0dc8bcf02da05dc5ef405782c2058c0ab814915a6155c2aa855108f6015c41684a918121394601848b09a606bc0d9816b179d0d4e0b08bf702ae2dc41a583c506a618ca1e2c5570aaa34fc5e787f717d50d4e345835318061394604416d82ae05240b643c389d630aa0b6c5570aaa05b2163c34f0c2505ee0bd8e3082c3055c2ab8555029205840b6c71108f5058627781570aae1554122824d029211ec15481d30f81055e1e181570c5605b416384ef02c10b1e16382f105da2fda163cb3305d22caa0b6c3c302ae18ac1608b2f058e2fca0abc3c30582055c69b816d02c70ffc1f6833d02c60cea0abc157009603b40ae416d89de05b20abc3c305820f1478e8156878b0fb41fd8b2887873e4c00e85570aaa052423d4345868a0f0c60882e918450f0e17a82eb18190d165f98bf705de2fea19cc6670d2d0cde2308c22858f0bdc60682c389de307a0c7c5570aaa063a160c5570aaa05240c7c2b708f505b660f816198120bb45a0415782ae2cdc60882ed17f5055e0ab8b2b05e62fca0abc2eb05f22cba0a1c5570aaa052415a847a828310ec1468d1d09a217ac77f40fb898213c206ac279083a3a0a05fc61b0c3a02ee2ec8dbf0c2e01363328674806b05cc06a400b8016055c64440018a8a) (ReplayFast.packedGroup 6 0xd65f7825707ea093412983fb006a0184032806700c62e0c0dd8bdb183e2eac11081b1042a05ac62183d3077227f201ac03517b6002c0aac14b1da900d661a8051178e2fbc0be81171756057c60f8ad7006a17ec2f8815482bf002c5d58bef042a0934129815f0442155c2aa818500021e8c23d418587ea0fec1e682e682ab01445e382ef05d630ac604863116ae2d8c0aa8c3c82d700044fc416186d236ca0abc28304c210347dc812882870dec1cf412180160a640c381db0c02047c0908fc7008a00a477e8f36817b093c1208208809f013c5ac8cdd02b9020e1c28dbb1a39009e06684528017009c041800b027d020e04180bd03a6055c0b08726810704ec23581431aa2050c05e816b0106074c38d416b817a074c38c408382760ae40a181af08d6103405e8285151a149459686690d622d1c0b586730b7a017433585d904c204a46d88e450a9e0de479380df1d6e126c04180bd04c23aac0e681d30466183c0c281d9091d06be235840d109621041ea846b035e37bc59341af88d602f413081af02510ae609d8478856b10cc2a78379080e113433486b10ca215b416383ba817b002c05e41af81160ae415a81af0c1a2dbc1614327881a2cb4193805c88f306bc23543439bde2cb2160ce9f036a391215dc43f0ae9017613082c080470a742bd401d8522346a00ac2970b95002e0058015027a11ac0d781390576183424184990bd61aec1c284f28017002c02e801d00460d0c3054015801609cc00a8023097e3b142cc84e304e6375c23c44e382ba38f223cc63505510f2621681a2878b161463343058b2a18e2005c13d08d61034005813d08d604e43638ea70dc9002e09c800b06be04f42358305035e0f12182c00b06be04f4235842f08a619ac2ec86691b7a126418282931b7a2674052805d003a2e4c0df824f1cee39c21e2c7570dfa10bc75143059d361cb20b5c42d0852212a050cb931bd9002e00580a11d8a0c12050c13d08d605ac05043b59e1e2672050c05d01420d8e2cf84f0814313ac0058015004602841e28ccc86b310b47554355851a13440558de8868704e405a42df8b6a157205bc0510349017602e802708d50176262805d05be10347d284c5016e017416f8343081a1f1c216861108a608d418a434385be017405b84c506850b7e05b816a8587024c40e405d89ca06bc05b881d00ba0d8c418405d898a06bc05b881d10620c04161840908a619a46fb835900ba0ad426f8d9d07923d440118f44858706bc215883080bb06bc161805d09d2138c16f42c3881a0d7c2628fb3085a153c16180b7081a0d7c2628fa50c22114c3e386d5051219a433587a10d6237dc2b687cf06020d641aa8605014a0ed408887da8587017405b84e909c610341af81af098a0b0c16f842d0c22114c11a82890cd62ec43d442df8c721832161c2711969017627184e906be02dc0d784c50586017416f860d068704e42d9405d9e76103402e87d5027217ca02ec3430cd6176402e434388a610b41a181390fdd017602e8611046a0a24093847901c21f5476b87b088f31e0476b877c858706bc161860d016e0b0c23c835f098a3e92161c4e309d20d7c2628f3b081a3e94206835f035e1e6c4208f270bb219ac16143c382ba069a05bc3c3016e13a428f43c3835e0f0c262860d081a055c30885d1051e04e415d43c386be02dc0ab83c28c4f10ac227462384f23a0230fc26b033a04a2306c15710ad17ce4208fb30dd517463f38fa510ad173e0288257048a069a2e5c2751c3d16ce206842d0c22114c11a828f0cd62ec436f45ab84e20aa21dfc0f3077d120e0ab877a835f06bc2c384830016055c40281610a3e09846a8840d0ffa1fdc3fd87f308520d8c227866b0bb204a479383c51d9a1e122d0c6450cd9118615084608b070c9c153451f89863d0a283c36308a513ce0ab882c891709c477344858546070a241c01d0046120c05a848509161b0c27981cb0d99122e011801d016a13cc245876d03961c5a245c01d004602d4279848b0e0a34742f285d91d5a1c0427ec2731dcd13ce14b846104823b9a245cee704e6073c0e5872c890b120c011801d016a1c3c0e5876309b21c3c73281cf0e6d120e09c80bc88f3102c20488188577055c37b42b785362e2a0a1c2b70576050a23bc27b097e158a23ac27b1c3902de21180b688d7002c3ff439b9e4e193c1cd44678842166425f8e9088c313640e0445f84e2394a1eecdd3024d0f266c1831d19990f163f980950e750f0e1b4882c872b0a1454643918cd636fc5b24343884e10b4217842906850d2e14e8ef4866f19a40d1c36f08a504d628e8b9c817b002c3e040b785720ad474c4087883a10fc2c18462804f002c0438027016e0cdc0d140b7823a02f2013c00b010e009c2308b81004e11845c181a2804f117423c8027003a005401180b71bca02d409a83378aa20c12043c00b066e021c4028e370b2e118c22086d90e761fdc00e8023016a3c2c054809119590cde20e830582ae2012181c43d07950b7e0ab87e685bb10f4231400b8016007400a807c855705f46b741d5880206a202ec79b01c2384a005c00b00b9058628c81d480bb01740b041d5856a0aec7b441af88860b7a0d1c2b9057607520b0c2b7056a05846408c8705d2322a0b0c2b7056a0c0c15b82b51b020bb46c64157810e05840ab82b7056a))) (q (ReplayFast.packedGroup 6 0x18ce219814b029e052429185290f6e089c11180f1047a04b410485e501b63c7a300c28504c2105c300462f83a21d4a300c6011c420f72316c5bd00b9183621f860c8c5310fc74a46278b3a2cfa306c58d167d182e2058ed88c0337141534575823a15d22ffc4d90379174606d8fce8aeb154c1518ddc852b0da4313407b80f60a4c14a85750e06072437f45c38bca126a0dac1b5036633aa2bec5d7171d01ee03d81390ae901ee37f81c90e0604e475c402184e6004c0a68149004201ec7bd40cb857e2002059c14b029e19c2012c0250296053c059813d022a032c3f1870d0396073c3af87350d6e33842e840cb827a0094065857c816704f401280b30fc615f60e987228167032c38680cb0276170c0e5875f0b3a02cc2e882991d71032e2fc814b029207440e681d30e061bfc2ce857d0e523b9434c82990c36032c02e45fb84561a6479245f983a604ec36045f18632046a2f1c4c1068117463f5813b0da216742e182690f3a075c143870d0bf6174421e821d0fad174659f87c31d961f2a059c6d100260524010843f1d262cfc3af80b3013a1f0c0538093194232740f68ca28b8704f4191c77f016b074c383409b85060a1437c40878832118a012c5c30b2604ec05a813d0da2026c04386e1004a1b6c26181d10d890096009802501263b0c20a830106ca17743228323094e3cec37380ef01c232ba04dc0130042026c2618f14816b170c2c9813b010e02d400980211c6e026c2da85d103a21cf22e8c28304ba174476581d10e8517460a6814904f606922dac41d167e0dcc25e8e50816b04f409d80b483bb073c39a40b58b26004c00d8021016a1f2c05481dd098602743e1809319450776009802101361cd40488ca282471a7c34e8d40810f170c043813d0da208c436040878b86164c2f1813d024611e40e1808703ba08ac14185d0810f021c2c98479027a17942ec85f109da3cea091c5e30b86164c009814d0292008409184c304f63d72091c13d029605342fc85ff08760a3c2da87350f3a099c04881230bae36f43588f09133a126410c80a51e7e1d7a2dac5ff04ba08ac39980910246175c6de83530f55048e00985f10246036c2da45ff8fd608ac3dd45fb845a08c43ce45f98026008404d8593083a052c00d814f0442088c08b85450ac213b405a853c8be7074437f45e38b86164c11e805504fa04f42f985e31d8e1f2a2f9c01b004202d42c9841d047a37cc71b814b126a137c0df41dd83ba1e722f8c5e304563c9c3d645e39e4e1f422e8cbc30f550ea608783a88b9714646e045c3827a1dfc0e88e370e5d16d62c9841d1e7614641d283a30e8236aa2d9c4431ebd169637c8daf109d15f621f8e928aeb073c0e981cb0e6a1cac1498eb887d712cc1f5857b07ce0fcc6f9824109490fae11e82491be60fac25241f7845607da2abc4d90af914f66258fbf18ae032465441ef838207bc0dd453184e23bb2290c1c11e0a0b1a28fc017001a027228bc1350c563b4a27cc415012631d21adc43106ce0b541ad44f384c21ad435d85d90bd604a4060899c89d70f64274c37108a9138e1a985e302c106060c08578897310a41fa43498a7a05fa1a3c54f068e0d2430286b50ad9126e2178e4687bb09841ee805c892717646df8f388923110c2ba44838bb236fc3f08dcd0ab50e6e20880e1073511ee2b283e707de15e46ee8216830337cc24e818088f314e45a1446b830e2c846f143ff893a05fa1fdc0551f9208fc11e8e0f03350fd6203845084a70de421483bc848b094c2a8824500a2082429043ed885e3e44227400b801612e21e9c00b17ad0e760058c12868b002c79e41ad801606b2198c00b1e8d0b7e0058e68858f002c61b42c380162b7a15cc00b0661093600585a4842f002c29841f380162d120f7c00b0ed107660058e7a8363002c5bb41af80162dea0cec00b1bf9066e0058eb28333002c75f418f8016145a0c2c00b1c65060600584f882ff002c23d4029801600a20b8c4430a6e15d2038c04102b9016e205842d05bd00d61158f22805f00d4017805104ae091412684e502e2052c78284eb0b3e069c0bf807100b62c8a0bfcf950e1905c60058ed480b701440bf8183175d00d601783f507f6045c08c8035007a19bc2a383cd0452016c2a4818080b70fec1fa83cd00a2094c122820900b6063c0b88bb718222e945e98185185d063e0288baf173e2f2c5f68be3030b01c43314171849a094c110805102e22e645d18b9b175201c402f849082e301440b88bd91782306403884930d2105c610c83b31495016e0288b8d17122e1c5c28b9502fa016c248403580a20914017825707fe0fb40d284eb006a05c43178184830301440c0418587f60fb41d0855100a2094c12282090aaa14842778185030306045d78bbf03e22e1a0c2c9890e5e063c1a241818d4a07bc0f98b8c82e313bc1a0416b95e229947a58ae882bf232444e81559e962312038c17d02e22f2a030c41718e900d60288061006a2eea030c19b03322d7201ac19d169500be030854b0016155c2aa847b00c2310c01a8b4117de30d40178051178e052c5ed82170bf21e8c0f682f9172e0e74604406180162fbc0288bc70aae155412282530a8a000423d8c41041607bc3c1402f801605541098bef00a22f1c01a8b41030209341298bdb044608840388c1f1a8e17fc2e1802f1869) (q (ReplayFast.packedGroup 6 0xd8430687c486c304f418b87bf06c21f32352c13d062e17c4246c7c50a9e0c5c3df813b0da60db421d8415055a0acc1588093091908ee15682b104751a7e14386528d3b1f8420b86a68d0b04e437d401b9b7e17643f0801b0ce911b621e8e548673143c0d843178672167418b841b06e6183431383f3084e110423684bd1f961a941e2446d88da0a0c34e868510063a2c13186b28d3b0a0c34e86a106ce20aa34ec28304c61adc34e8d9b0d3e208a35bc54d0d67105c061469f8a9a0a0c34f841709e6193c297c3b3169d11b615786d70dc60d9c1708d8e862f0c5c3f8813b100e1b741b3869c86730c5c21e813b08da0ce42ce86270dba205c20e8463100e0d7c34e446d827610f418b859d0c4e1fc436e881b05063a4c3b3880706ce1a1a19cc317027610f41d58627082e0a14131854d056611a423682b10dba073421d84f301861814747869d067214ba352cf9f06751a1636b869d0fe90c5e18b86850fe91a8637a865310551a7e37d882f0d3b0a0c329c0a90ca51a5e30985d71d851a4614082830d950c5e1b683168d1f1d6405386ce8d0f02b4329468586ca0c5a338c5d9197119be0ed88128ccf1914192466386ca1b8a32bc13b0da50c5e15682b11d86105418b4653855e0ac421c86b917851236246831e8c9f0acc15883e50bda04b231bc2631d9d18063e684170c0114be141846f08d21ad42f2861b169e04b42978ece8c5f098476540c385660ac41f285ed0bc204bc06181288c030f942f68bc2858b0b1431e45ff888a389a2fdc2790a3639022fcc081081a242449c83fb128504de12581368be7061c11f81e1034e376c023802887c33e24580435587f60f841aa44d187d611fe6f780ca8827104c1e443ff85620acc302432f865e0b2a1fdc28d06d2134430843eb88120f221e3c4bf09e101ee14b8275084601ea025c04b02b9087e1e3821f08fd004e00983ea80f7004c03d40b3802602ca0a4c01302910fde00983fa868b004c1ff412180260482005c01300150cc60098344835b004c0d642df80260cc2163c01305bd092e00982c6829b004c0a641bd802606f210bc013042d07ce00981f283b3004c0ec41b1802606c20d7c013035d0676009819c8337004c0cd4199802606620c7c013031d05fe009817e8053004c014417584960fdc2bd405380a6355469a817518f517c621e86268ba3102c0b045cb8816386c5b245b59b7a126a2d2c59f15c9164e1fe8b028b13164c359439d82b20e722c1c53503c608922bac0010a95155e142842d1ea914fe0d48f1d067d043e221810e88f3148c235c5911e810fee2c38e490a7213541a2854a87d715fc28c83fa848b1554122425387aa094a1e2c5970b690d2608e8dc8821f043c29f432380a21a8216ec41905b90b462c083ea858710842e542b984e6379a10ec2a10aad050e20c814280af09e402b418184920602105c58908f1082625d8bbc837b1544764418184ae0b0a0a6c5870571052622183490af102ce2218275052e01ea04dc1e309fd01ee2c28181078901562bf8054804b0a5c2c581c28043160c228401380f60084012807b029a05240598f7b1b6e09ec009875f03961c32009c323039a004c0a4877701361dca059c025016607340e987028137052c04d875c829f024c54840b3841201ea012c07b016606f40a68149029e1f8c1048db70d32105c33580250fba05843e54209829a052425384c10f86082478a81a48413053c3f1841304b63d242ae41bd804201ea059c07b03a602ca0a5c2610bf502ce0a58149032e02cc00981bd098211ac26287230e521c7438a841706d23e920dec1490296053478a81a9034a08f426f81bc83bb075c10e41b7882a31d2059c14b029a02ca0cbc27b16f1053e03d827b097e3dea065c26707f901ee03d8f9703a6077205ac3d51d3902ce15085fe8137052c1d4814b029e026c29c829d0445026e065840d016a004c130809b1f8a02cc37c8197054e29f42f28fb6832f1be47e2809b081a09840a486190c3618746de85d91b7e185c2d2812f1b62371c22980f1014a036c1af85f0816702d4065809b0d7a3f142a68261029605340a781491f5215c429182090c32186c6de85d91b7e29f46d884e11b8e182c4bc81eb0116123c0cb8223044e02cc696823d01e206940db8daf10dd082635e8fa90a4609840a582a714fa08c411385e501e236bc36040cb8296053c329401b8a021742009c20b004a0524769843d0036053c2ce8b3f1e2a15d40098537038608f41048dff022a0f3a009c01305a2052c00d85f30c5e01f463685f91076032c40a45f98296052402986008aeb05340a48dd0844316240e1420b8442082c2fc813b0c5215d40a486330c6e1b843b58e2f104118de0e68bc30d9118ce34c85e48bf3082c31489348aeb0a0c140813b0d910886110802486970de41cd4221908a082c0a5822104ee15d437985f90c66175c6de8ba706961eda319c815082a09840a681490252022c0d245f98c1a082a110c20b0e9e071c3148776841708842fc80250256082c11e82771d7224d2105c14f0292236410542218292009476982610296053c4228853107610cc142841106f204ec37986330c6e193c11e827704421d3c078812d1dba1792327c2850a9e0094130814f0292082406d81270bae36f43588613025e15cc1a888288c6f214c42282590f6d) (ReplayFast.packedGroup 6 0x195a059c013085e103408783ff0cd602cc229410f802610bc20682ad046e301c0598453185219ac2ec832f1a6e04a461d8bc5033e043c26182ca821f004c3a383db0e7102ce219812b0026043c09f849f0166108c162836f100d127e15c82c5105d10ce0098433093e0b1436344ff8a321084009840d0afe015479d823d04b6049c06d83a307e215e42bd849d042d127e0958f63021e04fa219c013081a195c11b842f08a219ac2ec8129047203042f742c5802610341b482c4869b04e437642b9886613fc009842d081a0acc1588eb70cd6114c2a78cb102720ae4364828f01850ae627f834d0272165400982b3056210b475b85e50d6a08d4133826b0ade148c2a5851b0d9e1cc44ce82b90d1d0d3615882b300261034216854f0c0e1ab424f89791d6e19ac22985e50d6a14dc2dc82350dea0d342b8449f8866004c216840d05660ac42a78cb10c0e1ab429985010cea127c41e83db1005127e253843309fe004c15982b11d6e19ac24f85e10b2a09d4182856707d61e1c793880a8a67129c27f85330b2a3f42299c43309fe004c20682b30562153c21686070d5a127c2f08eb70cd6167c2ba87f9100609bc026443389fe004c216840d05660ac475b866b08a60d7c2a786070d5a127c2f08f630a66049c09480db011614dc33a855d1db614042538faf0866382409c86dc8867004c216853309fe3d8c29b828f0b3e10ca29bc5b90dea0a3c29b45b9827213fa29bc013081a10b415982b11d6e19ac229854f018514ce27f8f6300260acc158842d1d6e1ad411a826704de15bc3ca85230a3a167c2a544ff8026103415982b11d6e19ac0b08013085a103415982b11d6e19ac229849f0bc21f34259c0cd1f390d76009840d055a0ac425384bf06b9127e009840d05660ac42a7842d07c9123679a817e88d714e474683f1086a15dc26a817e886b078c5a4440397aa066c31c43998aa22d7c31c82790a360fa4259847b042e091c27f819a86c3004c79380e10bb619341cc432580260acc41f884907aa100c3aa83251036108c25e862306c21582201c2b308ee3b341b0c50107361e62192c013081a0ab4158809516aa17742ed86450c9a0c941cc84a701c218e43cc435d8eaa02541ae8b54826b04d4769851d0a96085c28b84d504122d62117c22f0e490d7633385dc83ef20fc42a8f3b00b311ac25980158a6605fa009c10f03ee20440098411082e20dc7e5884c8027043c00a82b10566004c428854f0c26186402c87df04c20a141538361021e01643ef82310e3d07de08780590fbe005415882b3002621442a784150d2d06f615982b10d3901660878059082e213420a8ec51021016608782b10566004c428854f002a0f942f681390d6e1bc200ac10f00261acc4284013821e01644268013002a1f7a009c10f03ee1bc414181bd108610d4009883700b221342bf84030f6a17ec3c888271e4e175c6de812d1a3a0d743ba44038806043c02c884d0afe06f442181f70de2004c41b8f6f0f22146c2a54403821e06f442181f70de210d415982af0a4614e436587b483ef043c0fb4013821e0164009884c83ef12340878059166a21320dec10f00b221342c085370886043c2bc8491052e0a843ef877503ee13540de41f7821e016442681c708ee1d320dec10f037a20dc29b84430af20a5c3ef86890f6a0164426850103ee063c3c841bd821e14dc2218579047a124402c884d084215946f98515068905d62a9857b02ea08f40de8403093e37ca168c4d505a101662c38058887304242d94059821e01643ef8439088e197a21cc10f0de2209c08780590fbe09bc20b854d05660ac421c86130c0a175c30c86a30bca3e743f08d1d01161dd476c8ecf0aba07c4253861f0f2233743a6435d8542043c0e1884301e63a1c3da4059882e153408782b3056200942c5884300b21bc421a86050bca209c5d38d1d0f6a3a1c3ba4059821e0094421858b01461ef42628523104e105c2a682b3055e0ac4218863d00b216e40788e1906b9016620b854d05660abc15880588d9b062c0c4830e8d9703cc5d38e1507811b2637483db0dad1b1e41183d5103d1b1641e83d5108e17a62f486a68d87161c15181c310451b06217840b05063ed235fc42b0dc51ae637683d50dd10d364ce834d10550e6615682b3080e0e6235bc353104d1ace21b88268d4f211c01287e48d23211c2f4c5370886043c42682af0562161c74981710f7a20ac3bc8691098a1bd421580ad06ba17a409746a58a6e1a1a350c42b10451a1e2c387bc8cbf3a4c246421d839a14dc221821d0b0e1ef4365465785660ac42178cb08b0b16146198cb08ca720ac1b486a089730acc1588451097219a411b86128c03140432f44b985660ac40108239196112360e6877486c302043c8431785660abc7b88df10971043e09e831702761b4c08784110d0e194a087c317027a195c18b813d021e1fb43df87cd06ce0d843148760821f04f408744338a9e0acc15884170c0a181c35a86ad1e9a15ba087c3170fa60c5c246831702761b4c0878fcb0fc9043e147810f062e1f64219854f05660ac4300469f855a0ac40498415063d1a1e18b87bf06ce1f321b0c28b0d0d043e09e83170d4a1fb41b0813b0da6043c3e984110ca71f34162c2b3055e0ac432980a9087208e4162410f821e1e7c34f87cc86c304f418b86a50fda))))) (q (q (q (ReplayFast.packedGroup 6 0x21f219bc3711d490cbe7358eac86573bdc70b4325812602444e1431b885e16fc24d431789a61a2c15c42c5850a0a0c47442c38d020ae2001c0030b610ae6001863e8567000c32042b1800639ca157c00308e10ab600185a28547000c2d642438ce2179211dc0cd1d0908e6139800a82a7103c2858152823f0a7c08e84c104ee061c66e8be10b9e02640d8811f0a41070e0b081c2845f06f4584421d9e5219241c241f79bbe19ac2e841f186d20dbc57941c388a610b458541bd86d20d520dbc00304da0a3c20584530c2219a43358dbd0d6236fc1a98b4f1cda157427a848908fa12ac33b415782ae03040668f7e834707447c5419f9bbe19aa0bac1db1699052644981c910f9043e0e5886681ef0a7c0838583044a07642f940e3852e13642bb82a901670904600407f8362070203dc2a11eb501560dc813e803b105414781b716723e72009c5e50d6a2d3c784852301e20072005c59f196900262c08474800f0e040bf40038572004c20682b30562000c417842b000e002442a854d0c2619a428380e310350026003800305723f2c7e4835d1035001e0098003057220bc215883f0012001c42a40098026103415982b10a9a06f43098cb10d460e4c33a400780060ae441f8013105e1034003859108061e6479385d90cd60582003c5910649000e00386a50016000c009805500f6148c03f80090fa603dc3ec407f80261ebc07b87b28013098403f807b0a46002c00480131e4608ac05980f70f16028c41e40f787aa0c5a059c07f108e1e3c051c57f073101fe0058007002602cc137854d0026103415982b11962184c2eb86690d4619d4332883307b21fe203dc687000d015603f8006801701ec051800b0b0e000c3f282610012001c2238e8d0f7208bc791400b8012001c001857f00aa3b8c005862104b61e9c3e280350f0d028e00380130166004c20682b30562028c3098237062a004c061c40d0345028e009840d066d01ee051807b021e030a03dc01300f6038e137854d0026103415982b10c2606f42eb86690d46036c27084530cea1574045835f0a02129c72540c38a9a004c20682b3056220342148cb107b21fc2051c439000d002630e86170c36176430c8651000e004c20682b3055e0ac400480c301c615fc3de8523014610a41e0861301e23074108832a8147001c2bf848501460a8c2a988331e4e1e3c28d863904f2127423d40e38006004c3f2883d1fca1a42061c619000e004c20682b30562153430980b3885210ac36140098c36176430c80070026103415982b1087213fc004854d0c2601ee21486a08013187430b8013108e13ac40140078166004c00380090dda0f6436b4009857202cc37d8003043a1b4a003c0b30026103415982b1000e1bb400486f50a9a1afc65840078166000c36982b9002610342378007056611a41578429164e12e4334866b0ca217641de8f711b62086407b85d30d3614b2004c0b300261034004807b0d7e114203dc0b300061b4c009866b0bb236c406d82c2801302cc15c86fb0b0202cc37483610d9e09e400980090d7e0fd2004c0b300061b4c15c86fb06c21b3c009840d055a0acc33585d90c9636c41cb80db0a02083412381c2800702cc0098149000604e437a800901c6110c03d86dd0cc61154061866a81c700240a48003016604e437a8013081a0acc15886ed08521612004c003016604e437a8149002600947b186b8800704e4009840d05660ac42a68003196210ac05986e280070524012800301660d32001c54d0292004c206846f0012000c1598465056210a41ea81bd0c0e1ab433a85010b16152c01d81f101c614342d78694829302cc15c8684821f004c206836f0475030e321869e816702cc009840d0186195c2a682390256194a061c49f002610bc20682b30562030c0a4854d04de0f9430383ff0bda1784356866b025219d42ae845301163b6c33284a7021e0d7c40587d31a76163c40f8e931a3a1dc20a4c0c3093e02cc36280128187030c2a681490166211c2f4849e8293030c2a680b300260f6440140c3893e02cc009842f081a0acc15883e50c0e17b435681490186140433a8175174e0fdc3dc417585620acc009840d085e181c35681490186140433a83e50bda127c059884702ea36bc07885b282eb02cc15882b30026103421786070d5a052406185010cea1a9c24f4149802610bc20682b105660f942f080b301b606f470980ed0f29030e009840d085e0ac415983e50bda127c05980c3046a0984133826f0c9e1f943ca80f108be1ee45d3884706f6110c08d86150795030e15882b30026103421786070d5a02cc06184a712f2052440b8d2f10060dec1ec884682930ac41598013081a10bc30386ad094e25e41ff866b01660522061c013081a10bc15882b307ca1784094808b1f5e0ffc335845306be181c35680b31c12030c4bc88170293141c41540c38026103421782b105660f942f0812901160ffc335845301660c6c40b810f0f8a030c14587670caa2e3c39f40c38026103421783ff0cd6030c229410f85620acc009840d085e0ffc33583e50bda1b02059c43301660dec2108591021e110c0cf81490aca14541a2817509210526221823d048615ec75d8148833f110c1bd84210aa237cc11e8243029212842bd410f8b220ae40598389086615640fb40b38b22004c20680b31866) (q (ReplayFast.packedGroup 6 0xcea002c6a5075204240958d39053e00142a383ce800b09f400280bf8982092411e84c70785001616980bf07b61154336863b1ade0bfc2a38004817f103425584b904ba10b405f839908a60a9c53e866a87530424206816b04c210b41428fa508a6073426286690ce61ac42de856f054e148c1e78e570752146414f8de28a3327e411589ea89772a7c7938a5086ab042422282110795034e54e84bb06aa281201bc0d3008600da265c131079d12ae0e689f0872712fc7e44219881a12ac21682850c2215c472283710d6a1ac42658dbf04320e4c0e68ed9143912ae255816b06e20f6c6cd44ff917e2acc50984f386de0c6a269c42d09a5136655584131585134e22984610b99132e1b881cd14310f2656283c914bd0f860e5893a87933d2c56840bf885a1034224861d0c2e114c1e483e106e209bc05f8ad4898f026429f42198bae36c20bdc23d0c6905be26888c0800b349c1d583cf1b3205bc10c8d5b000a17f40bd44bb954e073450f44b9958a12ae0e68a38830b061404b80288437349c1e78d990436395c6ad44a598f205e46a94473885e3df20f3c47303ce3932250c18b035511ce2398e4c893f322c0648cca893b352472b83a889230fa466f447b894a05fa238c4bb02fd06160c2802888df074c0e58a1288d32af40558a1283f701440fd4465850a11861468fa288bf0dc41b48ae288870da41b78af4879b0b7c1e6838103b104de14f813683cf079c5ee43f582c22af21e2cebb041106160c2867887170dc41b4836f15a50c96790856c861f1114057830f04950876192821d037a0e2c55a430f87060c3a1dac1d3129d00d612e803487332c140de8a36872f12fc6ed438b96ca2aea192cf73142227a45058325140d0d860c381a4869b2aa41fd8a06865f0da41b78aa8864b2d946f583c886470dec20f868c843b294c4f4821d14a907de0fb802700f612fc13a8ecd0552092478d4321850e0b161338eca845f04e403d41f7804e166403d41f192ce073c4ed41c39996030468041499e0e0d4a03dc02700f605242cb84bd06e63f2c1e28f9f1cb90526013807b1c6e05240e181f103a20b144e1887d0c5e27320f8c8bb156e02a455689ad11760ed45654149804e01ec71b86290291070e09d807b80f62b1c01381cd147602040d181d113b5068e13d84bf1e31068619181be81c710241ed82bf089e1684190407b81c601ec0e881d311f9038e01380e3032f164426140ff832e09ec25e8ddb008e047c0ae40e380f6038c07f840d064a06841f5866b0bb23e720d0c1d1138503fe03d80e30ad6009c13d84bf081a07c40e1866b0bb203fc6ed808b1f3903fe0e68ec31445038e03d802701c605241fa8b35027d038e013827b097e10340f880ff032e061c6ed80471c76118407140ff881a07345118443145501ee013807b155a07dc07f8acb097a103413d8ab7037a058450686690cd6376c6de85d901160d4c09488bb04ce047c52c40ff8b02130c0fb40e395fe3b0c2ec866b038501ee0138ab7081a0584334866b0bb2190c215840d01260ff406585f516e6157c180823714b2129c309856907162afa013c0e3004e27740e78968804f03fc09e80e301fe06840dc8a71030e0a4c589807b162e10b409c88e7081a099c5c9828f1f7204a433480268343068409e8b12834328f41398ee7045d03fe0718ac903a625a2071c0e301fe04f40d081d3039e26b20d0c8fd03a224f20a4c1a308c903fe071813d08be038c07f81d304c61674314813b058a219c4ad8bc31d96179431989511bbe0dcc26081a1009e3972087c41709e62d3a07fc0e308be2adc3148acb027622ec14783530bca17641378ecb09c22ab40458373098234ec31340e3865e03fc087814913b6038c09c8b15171e23941cb8f32865f03fc087814902720d34071832f1d4a15f41b880c71b7a231c4ce8aec865f21f423489de829305244ed81c9147505261cc81390291043e07f810f065e0d8451d432f84e604e477388e5162a126404085e514de17640658afd0b3e0cba087c0ff04e63bbc07f8139021e11bc27e80fe88df11c40e5846e88e311a44b5410f821e224a237ca3f08d310bc205828f1f72138406680c11f4103fe09f845f01fe11a40e889db0e96105c59289df050a104c4e683690ba21844334866b0996131c3588dbf1f52182c7b084f5058711f41614469958e07de4d68ea7156d03fe07f81d3164a259c0fb892512d6256c2e8866b0ce629f431641f784ee07dc4ad40ff958e2adc20581610cd6176470b80ff155911964bf81cd1359117e22f81cd03a6244a22fca0d039624f2209ce171bde104a223c2670251110e0b08def1d85030e24d8dbd0cd210bc061422f845e2c5a21cc51f1c6910ce2538e66881f0b241d243ff86e634ea1fac9df1d4e2c2a1ccc97f1d4e28aa161c2c317650e5e0548b0686c304e4472807b1e5e2c5203dc58f00f5038e2cf80e2869b109c7e2858f1d250ace2ea82b285470a8c15940ff88162c9455b8eb106d2058433580ff1d4a26b207fcdbf0bb20a7c260811f0d32377c52c87e10cea068411f8f4b01b6140455f83a701fe34bc164824b06fa06c46fd43458816114c6f5865a8293102c1a6814906890d762ec8db8865f09cc26082a91dce092458a82438356090c24c414986d205244e6832f09350d362178148868b114c75286690b6a) (ReplayFast.packedGroup 6 0x6bc0fb814d084210c40e989188863074c21841af84ee047414d81db056e2f740d7443184ee241c5a3810d0d6910860e98916880714d479a41df8a3a3d9c690854b03be15021adc16113190a5614a864706b50d062c884230c450cfe25385a883c310842b084f10a2a06c206cc1e101ce0362185c92703ae24c2014c33f06820b241858028828f03940748028828b05140a3848e87f710c474b42338c1e08ca1f7c1d91e350f8e7358e4687c310641d140fd81fa2e9a1cdc50b07350f3613784828047131401143cb8a5201ea1a4c2731dd503e607c85e485b303c423642d188163d82151c2d905b60a8a11bce9b138d079e168834908ed034e13c851b03b63092008c23908ee143c0d18ecd08ea0fbc1f3827b097e154411b85411eae034c124801103cd03f62f586bb01f903e62ec8dbf01f10d26287817e846b08d41fe40b784ee061c05b8348878f093c120820c878b164431043c396aa25fa1d4ca3d1ec628ca111c2251bb2088a1cec42908562c2a1ccc5950c450e5e4e48ea715e90e3e0e988ee870708f46ef43818856274a07cc26f1f9a138406d808b041a03e40d543619d3609ac2ef41e38812078a1aec59904ea146c76685ab048e3092100c42b0812141a0fdc20103f50d362c88402826b161c09a409d850602721a3c27b072d068e76681a283ef00040fb43458a6a10d219dc58108d50c9621b8346861f09bc24942b587aa0ad2186c29f0a41048613b812085ff1034227428185020a14141889885a72d544d9425f916a2acc0418aa8846f16441e341ef8856223a0f1c3450cb612bc1f186aa80b301647e441a7839226a20c8cbd502fd061618681908307099c12f417995d604a2069c4f102ba034c26e41698cd604366df810c82af078c0bf4099813235540bc8c7a8133060c04c410d9c5a0d72069c18b19a500ae0158251094e2c6a055c0ab10c902fe1b48371128d00fe021803f0741014e03180671c4d01160de88ea8003000413981a71bce069c0008449008a09cc154824909da139c1ba8dcb035607bc5ea8f16808b103400081a704e604e405c8cb502d20aa413e8249048e009402282df0a8a372c27881ab1e2e13141068119017e0da41b889470396285a022c1a70a96055c2068001034e09cc09c80b9196a05a4154827d0492091c012853d00a62f54081804503b206946e584c5040e046c0868185071602fe05f80d280a73c6c260853d1ea6014c7ba4051846e029c028423791ba02ac44c40d381a6184448c40bf894a060c05f41b58aaa11c42e741a78b3e00020d0c5e51b7a01362ec8dbf0cd201320abc11701db18541e740d3863621b414681b50c2102fe0bb8c6e813305dc63940539e2e014a028c0a914610006224813f000202fc0288099000102ee13780ba80a3112409f800101a601447668449034203b433781570a4605a42fc81a71ae605dc6af41a1890a04fa076c0011d9a014422480ed081a068455e8ad11566058410ecdef1c2d034e00080d30133112404c813e84371114084813681a7000406983230a2d08661b483711539069e20681a706d2112c55a8a0915762af4137828d0ade02ee35a80bb0d75069e269846e81a7034c224854702ae04fa069c0011d9a10342c380510342034c27f41a1865e1034216834d08a619a433585d90c86069c1fd8e171575034e08480010cde01441978ecd0b0e1124165837501a608646c081a10a8e086a10cc3db09b23e9a0d3ca09141601cc50341a194f629dc15f8a74802b068400a88b6834302a4055888882b3061c13b8cdd034e381c28f8159034107be104817e834b076427841579c860e0408483cf092213046ff817f001a082416784e708ad03b6352813e80a3112409f8051000202fe07681090bfe185408d40518892014409f409d850a09fc4584051881a000413b8449023a02740b0866b0bb23e7404580bf030e0a7c5f0811f1bb60e5c1b084b703de10940288159061d03be1ce81a4817f103404e81610cd61764761800104ee07340e98ecd121a13041ae8916813b000404c81cd03a6243a04cc29f030e040c0848d39049603a4760811a80e7103421583fd01260c042fa8237071e157a00bc40d02ad00062248001027d00560538a08801f00547b2400180020dec222811d02120d5472185ff0c2a37fc00b800d001e11241ba809d0a79003e20f83c5002900165398f2716210006000836907160dc45308add1e96065c5704001889200141ba81970001001e2738c0080031034352800508920dd400083c9085a114c33486b1000e130405f8383001e025c04c802901de01cc216810908c215bc29183cf00ce046a088c3e11415000635280010751001e08484c1088a0a7c69c83550b4e003c04c8136800300042738e430412001a05fc109088a0f2c30a8dff1eb2046a007ce6f03510016002859108ea11dc1f485451c85001600280bf000a103435283c9085a114c33486b11a720d541f483f9001e061c10884cb1a92148c192400f881a0f2421684530cd636fc00782d3043902fe20686a5079210b4229866b1b7e0a7c05f821c800b1a94222800502120ea40888d3906aa0e0c10c8137042200da10cc11105fe34e2088c445000a04241e686a5053e086426284f0800b001408882111a91001600282110a8e132a17fc3550706042400780ef1cb6046a169c4c1059e))) (q (ReplayFast.packedGroup 6 0x1460b9840d001a0b1c0f7813900f61144091815b1fa613bc0288fdc82e70034074818f00df0a7c08d8e6300dd048e33585d90cd21ac47568903168e23c2006c1710a3a10342808139043601ec00683d5024619a433586b11b7e19d4098ca95168e2c42091c161156a07444e54047858205844ac400d827205c4206821b03de00340ad850108a2011c09185491ae6353c0b98c0f1abd048e0ad85491fa5011e3358dbf0bb23ab4479860b1201003609c821b00f614742808171001a0f641ea8ae71c4626e2006c0e9001a086c0f7813900f61034228866b0bb2011c0988e6300820b9c17f81231b2234ac1dc85451b51048e03d8543024613bc02882aa85ff3ab44798903086a23c2023c0e9053e011c02080bd1dd1011e074811b053e3ec402380bd00dd0b0633585d91d5a23ea10dc29f021234e408180e902360d542fb804307d20fe473384ed0679040e081821a82e3154413c82c103b62fa45d6818d028e05c2169cab3168e29da160c341027209f41a08b0f0272146c163807b05a60f5415cc429081a114c334866b0d62176415c8b4705822592169c341089216441ba8d9a858f11140848103026e03a4795820e84fb09f419742c183a60b4c55942b995163b0c53d427d86de0da40e889be84db34a46d083b31b3506660d8817f0332060468f408588a219a46de866b051e3914546899d1e12058c24a84890a4a0edc15c8cb106a20214183425f9d36220a009c271002504962068ea9024906de0d881b6846f144c1638181033206c468f420d9e3e19aa0f7c42d0739077e6cd8d290762363a0d0c24f048230920c7c24f04823c320b8c29f023a135c0c7820c80a30dc41b4845f06b226da026c1f700a2013405d8169004e09c4762812f881a3b9c7e2812f1c8e13cc2f28edd138504be43e846b11a10146026805102d202ec061834d0002122c0d0842d08d6104c4404051817605c4026816901c6122c028834d081a00042178e470bca176411b8ead015a2702028c00105163b14097837b083e1034028808303be0f342e1405180a2117c239412f9d8a0004145840d025e020c0ef8083085e391c18d8371015a2b720efc42f07c610c2097c42f00a204bc2f285d9089602b41a14171809a02ec0b48001004a07240b8410d821a22020dbc19909e105c643c81bd1105043675388da809b01ec02680bb02d205c4061810c834323ac16b888282e307340b8825e821b000443940ad84de0682026c07b009a0d040db80bb015a0c8c0fb840d02e209840ef810d03de2d4477b855b038e38444e541ef838e274a086c42f010634742f28dbd038e17646df8669021a27620efc4550106071c4f240ad809a06dc05d8171081a07dc056404d817606dc1a0832302e2077c0f783db03ee2a7421780831a3a2b444d985e51b7a09b402641ef881a3de2056c1c71d3e02b414582c113a5077e55a8083158906de03d8169017606dc45b81bd117e05c62c38170808b011446d41b780023e02086c6650ab503e6205840711c102ee0b48095110a02ec08689e901f213f411c89f504b2279a086c169012a005c44240f983ee02ee04a8973089e02560b4846504e2121404a859f1d9a08e4298800103ee091c124827d1f8a077c20680bb01f2043423040f99132280c5d380f301f102ee44b8a4514023eec51b8529077d004e0ba8012812b02540f7842f0176038c4be8a390ede06dc1b88a1881c709c42118f66817702540f7840b01c602540f7842f0b3e0bfc14780bb0ade148c77d854a85ff07bc2178ea506e2287a0f7c86f03de3a941b8888a812b025420682ff1306291474d85d71b7a0d4c51742ff885e0c147b18399069a034c253836b051e0f0c1d48a1907b20bfa1e1c2af05ff10342178f7707da0bfc33585d91d5a0f0c0798974855f0f541ed8a1a81c72614271897a812b225c4378899060a3d8c1cc842d094e2244446809501c6222a001c3d506f2037c28182a300063dc429582ae890b122c23242b182d221ca119c2b10465120e0ed8539053a088a0b8c17109aa06421b5c9851472289c50f809501c70dac0714477885e3aaa232c1691c150f0e1e18a228847091c77641e79d9a034a0b4c16903ce108c09c89e8884704e4206814d1426108c4bb81af03ee27dc23285291f5a11d61b88a0488473a9c504439988460e620b4c13902d2079c0e5891a88e30dc41b48a60886719ac7f24169829a05a2192c4e112f2022c21942b5881a0de41ea82b5064a0eea0b4c13902d1069e1ea8eaa82d3079c0d38fab1d9a2b4413b840d157a05a40b041a783ce069a161c28d081a2a3472285250a4e132416141a788e201ec0d381af081a06f453c85290cf60f6454e44718002069e0de81a688df0f541ec8a9e88db09dc0ba446b86de3a92161c42d081a114433585d91d56385c216840d08a219ac6df8e450a9e09bc02d855b02c60b0a230c6b50cd62d1c7f289fa88af09dc0ef4455838e27420c4c1890cf1113e75389ee870310b41c044319d5a27421a1cb8f13b1079e22781f708620734766840d072616440cb89f103ce27b41ea89f506863b0a227c431039a113c0e88972889f0a941a6807b01a6028c1a085910c4218e42538429081a0744227843512e9113e4e489d906de024c07189bc88973ab44f24431839a10c40e98904886b2d1c29486b51f0e1764259443191da) (q (ReplayFast.packedGroup 6 0x41404480ad07aa009c012812f09c63d2c4e8412f9e962792056c133011310bc2038105001a264c056849b01760a4c777824106b619a45c98089132903760518051080e03740a340e386de3a8206ec0a300a20414762842f01c603741478407006e13444df40e38146014408282751dde04cc1ea8ec500720094097897e81bb038c06e4147820a3b1413a800d13163bbc0b7413384ce051a028c0a30072003443884071e4e176402840a3826600e4051842f1d4e3a941b88adc82ab09d47754147880e03840a34133807204cc1ed83d5020a101c0068155004e00940b5815f09c6056c0b88dbd0d623c2424d8b4f1d1e03c429184c5079e395c2d28a1682e3175c793415b801a29820aac105001a00e409983db04ea3b147758155004a056c217838b1d4905be27980ba82b722740b788ca82ab00e41ea8105025e0aba099c105080e00e40ad8155004e009413581711e4e03842ec81470cd613a40994171801a11dc1ac88a482b704142cf8ec5013e0244667415588523aaa0a3c42f041a114209bcb93196d04d605284c51b5904ce0aa88c8804310b4010412386e2114a080c3911fc90086142802081b3040406c4109885e035e1b780d6820b00e47054103801a21c4753889e81a736f4358852f1e1102fe79388b88073053401c40b59cce37e2047c41f07460e941bf82c9026d016608a80eb01ce04da01cc139016a023c03d84450212395405f805904fa1034291853b1f0e3eb41448039132d016609c80bf088601641c080dc80b302fc22180591d4e02441cb81e316190166047807b00b202d205fc0b5011e08bc007c41f023a1114084837b001e12d4184865c811f023c05f80d301cb0dbc1b489be81c70dbc4e440d3817e023c753836f03a204e455440bf8272034c047842901ba02d400680e3017e13440e988f681c710344c5898708263e1c23c899281bb103400689c9132a035e23f8452811f035c047837106d226da047c139081a10a422986730b7a19b431d866b1b7e176433486b101ae02d420f8311071200347e5818302f2049c045808d011e038c2a689790ab60f34253847d0a020ddc1f8837f1cce02f430982bd092e12c433f86830c061a4c07280dd14fa14140818b47037a01744cb8977020e04da081c751137a0a8c1ec80f981920bf2072c995130e143427a8f8681c726c40e98900805b102c21483d90aea00b422640d78272034c0e8821881a710a475240bf801a269c2688986817b03ac20740b5817a034c05a80bd017e07344be40bf9d4e071c51440b5964a02d205ec0bd0d4a02d205ec0bd045e10a47f2866b0bb23c9c05f40bd816a0a9403d8fe50cd617647938b2502d102d605e80b501a704e44d58ea7156902f605a81d103a623ea05ac407017a02d421680d31e4e1764335845302720862069c00d0272261c7538a54817f04e4006807b034e261a05ac00d016a1764335840702720fd205ec40701a610b405e8f2701c217641ee866b046202fc22940d3880e003405a85d90cd605840e889d2817b00340e8838e816b3c9c59d8994812b2d1c6da8034809b0f542e54013809234ea006c1e9001a05a4009804d080a02545af813501f10256026840b080a004c0f4800d02d2025405a8044809b0134009810481473a9c46b404d81c607a4006804d01460f541ec801302d22312051c1e9001a01342148eab002607a4006816910e6004c0f4800d02d209c40518ee71105028e00981e9001a01340b4809501c621ec1ea82c30cf6220429180bc8027103400981e9001a072404a4013801a034c24181e9001a034c23281db014607a4006804d075609c47b380e5164e3f9406b801313ad0396148827103b619a43358e7702ea2792069c1e9001a025402680d3026a0a2c7bc83d5006e272a069c1e9001a05a4224813f03d2003404a804d01c603947bc40a38146101405ac5910c45028e1ae81e9001a02540268123078a028c1a080d30756040c7f280b48207071c08140b5838e02d453d412383d20034026812307b20f541e289b881cb0eac07280d6824707a400680950516013474e80f3014602f406985230cf6268a082c1e905620036006805588920152081c6690cd61ac42ec8b5505a62ab2076c8af11d62d1c47340b5850e096407980b5158903a6205840713ad03961ea82591335035e4ec83d513bd02f613c85910a3615941f48563185a066a058c26f0bb236fc770812681130a847448b7c80df0acc75b40518cd6058443c404783a6074447c40399d4e29e201bc369015211ca016c5011f310036592802d023201440068545056d00b600681db020e2fa414f8583023603940748147026e092c0c683f30112066404f400d806e05cc01b800d005a07bc09c807b161e0a7c08e844903420dd403781fb0716103415c845307aa3f740914037801a00b409c807b089200dc08b854906ea1514023403782e20034587802d0a261124212829f023a00dc10281ff09ae05fa01bc51303622c3c14f811d1cc6046c12281050266035c01b80bd1ce2071201bc29f023a080c0fe815b09ae34ca016c29f08920eac0848d39058e040c05880e91cc6010c020837501da0e2c6cd8d83005a345424380391bfe00da076c54301d9011e1c5826c801b00340238173823201466a1820e808f2c3c2068139001a0b1c03d805107b20f5402381d3153d) (ReplayFast.packedGroup 6 0x10340b0866b0ce617642de8e13006a036c5018107143e0f6416a8109148a01ce53e811b0c2a35aa026c01100de05a42068073004a02b40cb804d01760a145148a3701ba0582056c07300de00440b480bb09a22882026c47514220134505407380de00440b48173017628e2037c0ad00e600440b481cd004a07dc0de87c909a202ec5548ab5083e3f2c55d821900dd02262688aaa80e7004409c81cd002205a405f802503ee0404214808900e60c44134840b0a9a05cc3f48ac5083e2af423481610cd636fc1e6855b0aba0ddc28285090c0a125c55384b102de19fc26782ac818705cc2ac8179004e10a420580d715f502fe03981cd002202fc09c802502e63d3c56840bf802205a4056802503ee05cc5688601026d01ce0e680728177060c79340ad82720042039c02503ee10a40088169027200de0b98f9b156610340718446805b10a40b98ac51f3603841ea81248023004401b802d02e6226405d802503ee01cc33486b1168e03944438239111101ce01b8011005a225c2e8888e805b009401b801102e6226405d819709a22232008c037004a07dc008802d00e6130405682730472167c7ad82490356022c27085d70bb21ac43358b4709d622a2056c1bd039a22da039c28d081600940fb80730472104c4558b470a521ad411d8fac80e7104c0e688b4808b02b423688a6805b004401281f7006e05cc13781cd117e167c01688ca802300940008037002201cc0b98fcb008901ce0b98197020a19a435880bf01d900460128073000200dc0b980110726234c26881cd114622f42cf8456802300dc012807303ee030c33486b1168e004476688af017f073411c88bc802300940008173089202fc11c859f002222ba05fc0bf039a226a061c3eb1fca233a05fc66b0bb2073405f407383ee00dc0b988eb00e6235476280f480e71034214817306de073422988bf0cd219ac23385d90c86238c03988dc815b226c08088b8806f043401281f7006e02ec056828f0186102c27180d3024713ac50b40c384b2280400b8239142102b60b98a45024609bc2cf802d143d00de01281f7021a10bc145849b0186029c2f28dbd0bd619a435d84eb006e153c0418b6d0ae2149c29284c9015a102c7bc83ad0c0a36fc2ec826f09c219d44bc8163038900de24d8dbd0cd213ac1458173006e1744571403782e6103401b8b0c81a709a42a7842f0cd219ac35880d3028a36fc2b8856f00b6156c2938525092a142418b412382e6005c509410d804a0e4c0c68189021a04cc51b8017024600940fb827304b2002c4fd413382ea04cc05d410d82e604320c4c18d081a3de40d3840d06360dc424d81ad0bd61aec217828b0ae213140c4835f004a13041b181b6838b023423e82b2836f073454f41ad82e62ba20d3c3d502e906862448316831305e401382591ee610bc24d80c31ef236f401283d50cd22a2c0e6823903110636224818d031f3b1409f418d82f205cc22480250b22004409f406f84de102c14681bd085a114c3088fad0cd6133426485250bb236fc1e681290cea0ddc046850900dd03d60e688be80a3092c02881ac800710ac1ea837900060b6c07a83bc809b10a40264173829a05ca099c3d5026506260bc807b1fca114c1b78aaa8307176421940cb819629da0b9c1731c1505e6000802482eb07dc01241738b1e0a5c7ad8024826f04dc562401186ea00420b8c4b503e612320a3c26703d2054478e8fdf028d05be1ec829482bf0dbc7c441579c92135429c829d1d12055c111415b9a5e14440db414783ea384a09bc3d5069504be1bc839a8143061c217840d08a602841c1866a824702ec7a58a0a821b02ec51c8f4b148904261c98024820b23847f288e682072a741ec8ab681d3098433980dd0b7a00d4153823112650396140866901ba1ac444b88eb070a236a06ec2670cd62ee433940a1885a103405040b1885a103409b40ad943a020c57040a3882e02c2014c41f0051025e05d89f28113064c0444051812e062201cc27b1ead00960448039081a014401280ad014610bc06bc36f043a114a051c00d014621c2056c00d110204244c940258112009401c8877085e01444e38105081a03944da84530b3e19ac6a6857480a304147b18050814721e413383150401009605180ad004a10340288089136e00dc14383f71331028e0568025081a022405140ad804a00e40448874814726dc27189bc804b01440828f63081a107c01c8089015a009c0128381024619a43358dbd061e028c44040ad820a01447b1840d0072022427586690cd636f40568881174e028c1fb89a0815b36fc137855b0a02167c2ba40a393a20d4c4f240898146022408280511ec602b416b8ea71d5a388c33085d70a02129c6de86b10936167c2a58523169e2b8c10b8ad309b6285a056cea715c1028e044842f066d022604481050072163c05180ad04ca041402880391ec60094086802d004d02b675388c2805b0dc401640a38072040a044c039020a01447b180a30112073c4304089820a167c2ba80890a021ab433a40a3839e21aa044c039081a16ec30b812307be10b412f40518072028c028887b011203a406b80ad13b1035e4e58369006e0c6c143897d1d12266a056c05101460224074803910f6138c4e54089814600e4028887b085e00344c781051d8a270420480d680a3028c02880dd080e)))) (q (q (ReplayFast.packedGroup 6 0x2892044c001141d02160008ace8103000458c407f8002290a039c00113c501be0008aee80c300045314055800226ea028c28f0876006c35a85e5169e04b429182d8809b024c5584045850a018201dc51f080100de0d88181038100ce01d8f2d1db100b67b68e16804b02445b04021836211ea00bc00117e1004600089ae801b00045e440058a6a026a001c08100030044000800d04ee061c0ba84290006047414f8be1023e06c46f181c100d6381c05784a7097e1034002801701162a447ce815f1d41005e0c3827701de02da002c0050002000c008800d023e061c14f811d04ee2f840d881c11c0e12fc20681af02ea10a40dc8173065e114c33486b1168e0b4c2098a7e800b00040018011001a047c0c3829f023a09dc5f081b10382381c25f840d094e05d421481730886114c3358dbf000a0b44130802c800b00040ba842900060044006811f030e0a7c08e827717c206c40e08e07097e10340b9844308a619a435881af03720b4c06b8ad08007000402a801080030044012802102ea00040018005002e074c238828504de153c20684291f4a3e1c22984890a521494334866b0ce605146df85bd0cea25e402e847d092a08ca00bc025002205d400b829f04de1034214800114aa0584334866b0d6219442ec8dbf0d32377c5a381270cea08fc52380db0a02041c78e8225074a148c15a8a56802f0004019801703a62172019c0250002004444d80a106e22942002c001009a29740e9892880071034008802502ea00040b98a5f002e229414f8a6b06d20584334866b0cda17646df863b1f3a36c4761808b0066023406d8a69068e13045398ddb0cea08fc280800314da0e9c53282bd07b20b5407c40039b7e25e433a847d0a9a194400081730f2e10340ba842901be0e3428180a307f6125c151800304a60eec3128a4e800300440128021000a013401b8045081a05d42148011004a061c0008051098201bc14285570d7a03742b784c508a6148c104835f09e2131c2a48f1b02ba05fc11e81a903ca0932037c025002200140268051081a05d41ec818700e6107c03f88b3053e01bc081407f881a138c081407388de05d2028c17507b22a94027c1d3129501160128011004200dc2688005009a01140ba8429002200940c38051050a02542ab86bd01ba15bc26285d10a46382c14f8de303822a240b3804e80a3001401b84d102ea0f6454d404582ea0f642688ad8806f00940088021008a00dc206800502ea0f640088025030e05cc028841f154e005c465829f15c601be0b0866b0bb236fc1e6832506fe0df4164824b00fd0146002817507b201340b9816a808b00140ba83d9009a05cc578403784ce1034002817507b210a40268173005a035c56d402d82e62c0c0718592804309cc7774005800a0084016801102e600940ba8001030e2c9c33486b1006e01441498045172602fa028c175164e19a43588037168e103433585d91c26036c6df8025002211240378a7d0cea0c9c28083a501960b2409f8d2f07e20dfc028406f82ea2c9c33486b1006e2d1c53f828501d100de0ba8b270cd21ac46de8025000205cc01b804515322e9c05f4037881a05d4593866b0bb2384c06d86730b7a36fc1338429004a0044224806f0cea14041fe80371a5e02f41f8837f027e0146028808e806f05cc01b8035151d01be0b98ad1006a2a62022c01103ee09cc0cf8b26805b00b40088299004200940ba818704e604e42068267164e19ac2ec8ddf088e022c32a80450162134426088d2808b004432a81730982164a016c04500220a640108005004a05d40c3840d164e19ac016806f050a005c1ca8e4503a6148c262810b0382013c435406f800a00840128175164e19ac016804509a210342ec8e1301b6111c0458ab1098206a402dcf1d0169013e05780f6808b0014010840d04ce00440b9802502ea2c9c33585d9088e384c04580db005a164c26081a9009e02d2016c40d0bb2384c6df8a7d0cea1a6428081eb028d00860088025081a05d4593866b0bb201ba002c01102e600b4206800500e610b422886690cd619cc35885d90b7a099c0ba84471e4e2d1c0458131004a016c53e84a700ba195453d4005805a1034039842d08a219ac2ec8f2704ce01140028285004203741188962808b00440128187081a10b4228866b053209cc0588ddf02722382002c025005a1034039842d08a219ac2ec8447011605d479382671b7e153c0088299042600141888ac300b629f433a84a708fa021402281071bb608fc01d822480e700b40b98175011201cc1e44089802205cc012817504e602ec593819f162100b60028197004900160bc840d005a009c21484510cd61764002808904ba0a140108231017603744b14089805a10340bc80270852114433585d9015a022205fc13901d902260bc8027000a02ec04440ad82f2009c2ec8005002200941398ddf09a202ec57c400582e6001408080c2805b1034008802d085a114433585d9004a01be1a3808b088d00b60ba806f005a01ce0e9817301762592037c02506920042026c01103460092008c175002204e4056804d002201bc0b48073050a042405f80dd0ba2048a05fc06f084101ce056804d002201bc0b48a09081a0584334866b0d6217645a38e13140a27dc06d83d905aa041c0848073142102b6026801100de05a40b98a131462) (q (ReplayFast.packedGroup 6 0xb940dd403785aa006a002c2370b3a02340028198806b02dc05d8045016100ce2c18036805b0afc00d4023883e105c13785d91b7e0f34094897907f20cfa00dc033003603e401a8aa700462a841998220804700cc00d80f9006a2a9c21f802d0b1a008c02a8033003600e4552826f07fa175c6fb8035154e03e43148a9d179a2812016c07f00aa0c44019801b00722a94041802c80ab006c0198a9b01f200d43068aa6806b00cc00d80a100de140402a8033003603e454e80b30c4e0fc42208d2f006a036c70640b3886e105c0378501003600cc07c80550832153c54d85c11c2e0c042ee85e107ca19141bb8e5f011101be00d803300de028601c8aa4812b0dcc25e81e080df00cc00d86750d4636f4041806e80ab00cc00d80f900aa04ec4594083803600cc09d80f880ab00cc00d8055154204ac07c8083154a035425d85d71b7a01ba041c01b006603e414780830be22a6a041c26f003600cc07740558066006c09580550bca01be01a8a9c80ab00cc00d8a9f00aa01fc20885d91d36269400d80330bb212ec13b81db01f203545a68aa480c313041b98e5c80ab0de421d8033003610442a78529174e03cc07e85e50bce18142db83c1069e2a72019c13d014204f40e78032809f0a1c765403580360d4c4594033804e015200dc01b020a00cc09d808280670414314801b80de006c0e881d311e9006e01c804f003600cc01a807f020a0a9413b81d3066a377c35a8b4700f610f45ea862703622514015814f094e056201ac035005e074c0e68121121500d600d803383a6247200dc105050a042400d807f0d7a07a42ce8033046200d40308944806b041431384270165006e1428f4b020a0a941158095006a13e403d861b087a006c3138ad4821300e4027410583a60282077cecb1539018613083fd0bb2186c0e985d701260a94030807f014204ec19a8f3110c1018600e8035113a04ec03040e1845a0772059c373098202ca037c06f0276038455388cb020a0984141806f0072167457880ef15b6106c59f83f315c63abc2f285d909c22e3c04585e313790416130828300de0dcc56d80ef9d962b8a070c13d00dd02ce105859d09e239fc4a6402d953600b4459401385960b3c0098b3e811b0fa46d540398ab2023407f813d0166156404680ff1c6e04f420e85910072118c1f980e10336143c2b2823d048230047c140e1883a16246f9850f048211ea059c559011a03fc71b8f830ab2023407f841d007216442768df3047a02ca046c0e1083a02342c884ed033636ac1a240e19dae04fc046829b020e160c0cd4097994e327c1d88caa811b164401c8ed709e2023400880390b2210742c48df30a1e151411f823d048205fc1128223038206141e8408d8b2238dc26183748073156404680ff0676079c76b8011034600e425184dc811b38dc26f85890b360ce47c140838106073444540838c1a020c0e68a148107082c6e182611d96073450b407f80fe29d409e812280ff0234454808300fe2a1a046c13b0245020e09181cd0c5227e203fca81010627e40918285178617946de861903a2266471b8a850c6e377c53e82771491009e2cf82731dce0384077800304e632d407f81391dde3d6c03f8133048e092404b814d004e372c78b817a804f156426082df011a00b401340ef84e632d4777812481c3072c09c8f5b0492091c070800304e603bc05f80b10282025c291814c81df072c04740e1852e3d6a04bc273196a03fc09c8003021203840828eef1eb603bc04b4109827209cc65a80ff023a3bbc7ad810b01df0924077824281c309cc65a80ff04de04e4793812d01c2142c2eb85db094e36f43048eef1b9605440fc81d70212126409240ef84e632d407f8139094e130400180ef025a0474195811e81df041419580ee829b12041f7412d9e4e37840a940f1848208fc149843b051e36f4358812d133a03c405282251da236b207fc14d01fe000c0b9827b02ea166401c8249055105d60a680ff02e6068c00640ed84ce098407641738022000c0b980dd01ea03a409c80e3050e0b1406f4173839e000c06180a302e602f40698139017e0a1c162808e81ff05340c78ec500223b1407f800c829b02dc0ba814d0b3e0a4c7ad81cf01c905d605b81cb026105360e98102802f06c40d24011802e0042044c30106ca0c7a02cc10304de10141f3813f02ea107c080809307fa175c2ee85e10d621914357855b0a02026c1808365063e0af41d28059029a02241c2808482eb000c0b741738326074400841678392059a040c54f0a9a02020b7c0ed021a3d2c081416b8086398202ec2550d9900ce20b805d0c3636fc019416980920b320b3c1cb0185058e68e80de82c3010c167400180020c2a0afc00103e105760008a4c828f000454b413780022602099c001112904c60008a40824b00044ff412380022a0a08fc00115ed047600088de821b0004560410b800228d2084c0011159041600088a082070004566410180022aba07cc001154503d6000899081df000453340ed8002296a074c001133d039600089e081c7000443f40df8002273a06ec0011389035e00089d481a7000449340cb80022452061c00111fd02fe0008868817b000449840bb800224fa05bc00112d902c6000896e815b00044b040a38002254a050c0011291026e0008ab8811f00044ae408d8002) (ReplayFast.packedGroup 6 0x400680070006005c00484ed00020dcc0d4804100fa006422c845d023206a403882770356062c1e3805d09f606441c3401786e600dc01a8859001e00a400b82ca806f01241b9862a805b01347c14009808a000c0238009004f012c062804e8013303c0238045000210640018007001a014401e80350c52002400a80270cfa0dec03d804f022e00dc04b802d039a024c486404f9f62012c07980c9194d009e08a811900ea009c025403d80a2011c0008419000e00f4027807b07420454181405186e60002027c00706f601ec0008373007b011c022835f0002001c0068017007a0054026c4e7037d00f60018001000e003401e803780f2012c0e98117012e013401b809315510136673817719d9012e7d8803f018231540558c52808f011c1bd82e0808f00040038003008a011c7c1841907420e7c103804989da06a2023c6590832094417081bf087a0dec0a18ebb0661011610880a506be000c0008007001a0dcc05c8dd50c52005c01e81d300f200fc049804d1f3622d453b841704de26742f285d9024e036c33e851706f6294c070807a807f311c62480ab189900f6016809d007a218c496895712aa043c02883ca807b09847618093082a175c2ee8dbd1bee172432280d1007a21944368301011210dc0598356807b3b2c4ce895e805b24e442f8941125624dc137804e805321640148939125624dc575804e8053074404e804704c23b2c47b4017878a38dc42c800f008a005c0e8809d008e0b1447b4017927224ac1908936801f074c0e7805500f202a44d44003801a000c21c8003001a3dac0008373000638fc01680fb0002000c0038e3f001a38d4036800f005a01a4046830300f6106c231843f098602e403580a509be397400b82cf0a22152c291809903be3bc4084809d00522192016c00108b600ae313800080532ed45b685e5004625c2007c03d1cb5000e0008007001a000c01e85f700fa147c1b9800f002a061c2608ee9047a167400b81191c9e3c62007c06300ca00a46808ce919de3364084800e8053019c03180650042335c67d80ab076233d403d805302c1008606a810919aa339c676800f82ee0854497400b801e00b450381d31219000e00580c7018a0004003800d002a000c28f8fbd06e606d47c2802105c2196421e81bf09ca2cfa010c373166232140558c7f1f3e0cb4091807b0c4e16741d883f118be04540ad4003802a031c0628dff00422cc47c28b33190a02ac63f80491f3e0b34196812300f60ebc1d88c8d18be151408a800280430dcc015809f030e3c0411e84e709da056478c401580fe074c00a400b8002002c067802106e6147c3188027804e006c0798dff19e5009e67b80b31bfe33f2010cd01003603cc67a8cfb00920b342f882e08017000462c8b1f163a002c62b80d5010631546298049059a0cb4167812305c1002e1b9851f0c62314c0558dff18a9001e09e800080073f3c08983e08003002c02d800701fe000c06d803f004e167c77782411c021f8400085d701d236f478180de801700fc01381670101001e00581c900b6073c01f8ed7019602dc5c785d7000e055c058400b807e003476b800301b6009c07180e50fc2175c6de8163026e001c0ab8072800f03c4005400380b2016c001803f004e00e400381570016012c11f825b048202145f4808f01ea01cc07885d707fa138479380dd0116035c0b880d9080602d401483290041023e0e78b8f016203c42eb4085807e009c0404007807e01640138007010304dc0e780ca800f03fc01f859f00b6000c01382931dde09047008147000203d407480730186075c11681dd0d52057c06b837b01be0b1406e800702b5000620b81470a9a000c0e78091171e000405885d906c202040ca85231e5a3be2040c43b0d6a17942b981351339016e01f8027001a038c0e780be80b300fc0138166809703940e481cf0262055405b40459236074471b88ee807f003409f40358c523e0a007c111039a074c488400d827604e4006813b0272000c14f8039164a003c0e980110162034c05b82850d7a3d2c04780ad086e39d42b88523098a378c6fd806b015e03dc0ce815d0069003e01c81390206000c20b8059164a021404080ed0022061c04d8437001e040404983fd0602175c2ee86130c8a0ddc04482bd007e0e841cf80eb01ce14440d8830c807f040401c8103082e026c049800301da0ff42ee8645011200b4086400f8272026c05d8039000601640b78139002213040c38003053e003c03d8045006e01e402d8107014605f401f811b0096319201fce7d00fa05ac01e8e67007d028e0c38c771cfa01f42008cd080b7061c0ae8c771cfa3ba47c781d4806b03fc01c8003006a000405d80bd01a6028c04586a90296130402d80ac806b057401a412585ba023421e81650595014e21e8052824710f4702412190ba247c49080a9812602a41b280d10b8a171c6de85d9046a2f0a08fcd131a0e0ec4687411d998a332c1d88cb2814702ec05e827f09f2028a00dc2f9003501e603c801a82170db400d410986ce006a082c2f7003503f617d801a81f30f5c00d40f385e6006a077c2f100350356177801a81670bb400d40ab85d6006a053c2e90035017612b805c814300bc1e9408385ea006a03fc07f0156216a03fc0a70152243a037c05511ee074449b4055839e074c4d3404585c6))) (q (ReplayFast.packedGroup 5 0x51435786130ae215bc33a84f70341000e0b08043022e01f403280030232004c00c8545003500b6084810b15e900ae00980298052366c64a80ef1b2100a601480fd01e6363a014cc8901aa323a011cccb1982029c663401f998a02ac65f4017842e005a008c013005600041f985f7003d002600480110012008c64080a7190d008e00480ef020a35f2001c2270005008624e8002802b008401180d50029008e6b180ab1ad100866b58d6f014e3592000c0610001007e6fa800080370f840004019811a000200bc2bb000100560418d6080271674000401181fa03540418c7c801f09dc7e381ab049e0282005c00f1b0a002c64a400f805a03cc00d8d7e801702cc6c840098012360463f80f31af50026004801b01663632004cc850156322a002c00d002200d442c80090016001400789b3051e09bc4d48ecb0be201ba007c011001600240068859006a003a002c00b0012003442c8011006a0014007c1cf12860a3c5c7800f0bad00160058009001a21640088035136609bc002801300de0dcc4d4835300461792009c28f0025001600688590022002c004826f006a26cc147807b1f06000c002806f00273b2c4d4400593560dcc002898701f204ba007cdbd178624e2005c00903a2004401a81d31206098c00688591f06000c08784170a463cc4351855b0b3a3cb2004c00903a2074c01c8900801300240068859002200d47c18003001e073c49d894312820a3c02b85971236002c49c400f8012003442c8011006a3e0c00189b3136226ac14780570b2e261c4d4800b858a02540374009801a216400880350012073c4d989b113520d4c2f285d91e4e261c1a0800e8013003442c8011006a23cc4a181491271000e00480c7019a002c6078003001a375430a8cab022e0082004c00b0012000c0008007001a167404681170c2a0c0c03d811d018237540e18cfb0762335a005c0030012002c24f853d0026032407982111989004e000859d00060024005849f0a7a003400a84df042232140558c7f0026021c1ff8f6b0599005601780010b3a000c004800b093e14f41288007001a13c400a8c85015631fc092807b0762007c0188c5e802b084429e400b8a7a033c0668c4d01aa084462440098032003400080070006005c004837309ce13b42778029002a0304005802701722ff40168c87190231c46498c9100be0c7410f805502f6378a016cc8301563222005c659042206fc62d8c5318a206cc0054015805200fc32c8211037e0054622402981920314014801b005a0844652402981923ec46608211005100b6064801b01e632f2014c0b3198d00660068dd5000e0064607802c8033) (q (ReplayFast.packedGroup 3 0xca001cdd500150006004800300020084114801b002a004408c8117001a001c03d801f004a00746ea822900ee004c0388121063206a40f684df096e047c00b8018803f00340048dd50012000c0108229002a0464000817d063201c46a1801d84ee393c0bf81d90941002600980088037008c00f80d5010632f2004c01b0051000600d8009000217dc01540098a3e10040b480088003004c00d8001000600a200dc02105c1006601681090032003408588cc803300e40038019076a2aa200cc09300322aec76181cd003a175c5178f311525006620a828f0876153c1378e170656053c0b685d70bc212a418984ad0d6a) (ReplayFast.packedGroup 2 0x8051000618ac27686310352001c00240038042000417084ef00a2000c01d800a8007003400080030172008417084ed0012009c0bd81a9023201c400782771c9d00260038f8280070034000802105c2139c2778003037e002c08b8c0f0532))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22262 : (runProg 6 (evenMask 217) (s22262,get4 s22262 0) p22262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h60 h64 h76 h78 h80 h92 h103 h108 h116 h120 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u116 Z2628 116)
  have u115 := (R u124 (R u120 (R u116 Z2659 116) 120) 124)
  have u114 := (R u124 (R u120 (R u116 Z2665 116) 120) 124)
  have u100 := (R u124 (R u120 (R u116 Z2671 116) 120) 124)
  have u84 := (R u124 (R u120 (R u116 Z2672 116) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s22262 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4582 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1350,Z5530,Z1350,Z1350⟩,⟨(R u109 Z2326 109),Z6554,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨(R u1 Z200 1),Z5220,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1555 29),(R (R Z5664 u100 100) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2529 49),(R Z6841 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3813⟩,⟨⟨(R u76 Z541 76),(R Z5325 u84 84),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u45 Z1873 45),Z5809,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2946,(R Z7145 u108 108),Z2946,Z2946⟩,(R Z4256 u84 84)⟩,⟨⟨Z1003,Z5426,Z1003,Z1003⟩,⟨(R u109 Z2121 109),(R Z6166 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u120 Z3292 120),(R Z7741 u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩,Z4428⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4626 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1407 u92 92),Z5552,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2361 109),(R Z6602 u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3620⟩,⟨⟨(R Z298 u78 78),Z5242,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1594 93),(R Z5711 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2719 113),Z6887,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3868⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5344 u84 84) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1947,Z5966,Z1947,Z1947⟩,⟨(R Z2997 u114 114),Z7318,(R Z2997 u114 114),(R Z2997 u114 114)⟩,(R Z4296 u84 84)⟩,⟨⟨Z1138,Z5452,Z1138,Z1138⟩,⟨(R Z2184 u108 108),Z6256,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3317,(R Z7817 u64 64),Z3317,Z3317⟩,Z4472⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4672,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1486 93),Z5579,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2412 109),(R Z6708 u64 64),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3668⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z5268 u100 100),(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1733,Z5733,Z1733,Z1733⟩,⟨(R u120 Z2776 120),(R Z6994 u108 108),(R u120 Z2776 120),(R u120 Z2776 120)⟩,(R Z4190 u84 84)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5371 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1974,(R Z6028 u64 64),Z1974,Z1974⟩,⟨(R Z3051 u115 115),(R Z7532 u108 108),(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4336⟩,⟨⟨(R Z1198 u88 88),Z5474,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2215,Z6396,Z2215,Z2215⟩,Z3351,(R Z4516 u100 100)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5198 u84 84) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u29 (R u14 Z1503 14) 29),(R (R Z5609 u100 100) u103 103),(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u80 Z2481 80),(R Z6778 u64 64),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3738⟩,⟨⟨(R u14 Z478 14),Z5296,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R (R Z1812 u100 100) u103 103) u115 115),(R (R Z5766 u100 100) u103 103),(R (R (R Z1812 u100 100) u103 103) u115 115),(R (R (R Z1812 u100 100) u103 103) u115 115)⟩,⟨(R u120 Z2868 120),Z7086,(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4222 u103 103)⟩,⟨⟨Z957,(R Z5398 u84 84),Z957,Z957⟩,⟨Z2031,(R Z6098 u64 64),Z2031,Z2031⟩,⟨Z3205,(R Z7688 u92 92),Z3205,Z3205⟩,Z4379⟩,⟨⟨(R u93 Z1292 93),Z5501,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2299 45),(R Z6498 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3458,Z4536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4592 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1354 u92 92),(R Z5534 u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2331 45),(R Z6568 u64 64),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3566⟩,⟨⟨Z244,Z5224,Z244,Z244⟩,⟨(R u29 Z1566 29),(R Z5672 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2586 49),(R Z6855 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3820⟩,⟨⟨(R u76 Z545 76),(R Z5329 u84 84),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u109 Z1905 109),(R Z5826 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2964,Z7207,Z2964,Z2964⟩,(R Z4266 u84 84)⟩,⟨⟨(R u93 Z1076 93),(R Z5433 u100 100),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2136,Z6184,Z2136,Z2136⟩,⟨(R u124 Z3296 124),(R Z7765 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩,(R Z4440 u103 103)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4642 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1411 u92 92),(R Z5559 u103 103),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2383 45),(R Z6627 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3637⟩,⟨⟨(R u8 Z309 8),(R Z5248 u100 100),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z5717 u103 103),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2742,Z6893,Z2742,Z2742⟩,Z3876⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z5350 u84 84),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1951,Z5990,Z1951,Z1951⟩,⟨Z3018,(R Z7376 u64 64),Z3018,Z3018⟩,(R Z4310 u84 84)⟩,⟨⟨(R Z1144 u88 88),(R Z5456 u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2188 u108 108),Z6288,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3323,(R (R Z7832 u64 64) u108 108),Z3323,Z3323⟩,Z4480⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4691,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1490 93),(R Z5588 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2435,Z6722,Z2435,Z2435⟩,Z3684⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R Z5275 u100 100),(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨Z1756,Z5741,Z1756,Z1756⟩,⟨Z2802,(R Z7008 u64 64),Z2802,Z2802⟩,Z4198⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5377 u84 84) u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1983,Z6046,Z1983,Z1983⟩,⟨(R u124 (R u116 Z3089 116) 124),Z7544,(R u124 (R u116 Z3089 116) 124),(R u124 (R u116 Z3089 116) 124)⟩,Z4344⟩,⟨⟨(R u24 (R u8 Z1204 8) 24),Z5480,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R Z2236 u108 108),(R Z6406 u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3395,(R Z4521 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5203 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1507 29),Z5624,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2497 49),(R Z6799 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3758⟩,⟨⟨(R u76 Z499 76),Z5302,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1819,(R Z5773 u100 100),Z1819,Z1819⟩,⟨(R u120 Z2874 120),(R Z7100 u108 108),(R u120 Z2874 120),(R u120 Z2874 120)⟩,Z4227⟩,⟨⟨(R (R Z984 u84 84) u115 115),(R Z5406 u84 84),(R (R Z984 u84 84) u115 115),(R (R Z984 u84 84) u115 115)⟩,⟨(R u8 Z2039 8),Z6114,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z3209,(R Z7697 u92 92),Z3209,Z3209⟩,Z4388⟩,⟨⟨Z1307,Z5510,Z1307,Z1307⟩,⟨(R u109 Z2314 109),(R (R Z6506 u92 92) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3464,Z4549⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1359 u92 92),Z5540,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z6576 u108 108),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3589⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z5228,(R u14 (R u8 Z261 8) 14),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u93 Z1580 93),(R Z5682 u103 103),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2590 49),(R Z6864 u108 108),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3830⟩,⟨⟨Z557,(R Z5333 u84 84),Z557,Z557⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u124 Z2975 124),(R Z7264 u64 64),(R u124 Z2975 124),(R u124 Z2975 124)⟩,(R (R Z4276 u84 84) u100 100)⟩,⟨⟨(R u93 Z1088 93),Z5438,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2151,(R Z6206 u108 108),Z2151,Z2151⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R Z7781 u64 64) u108 108),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩,Z4451⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4648 u103 103),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1424,(R Z5565 u103 103),Z1424,Z1424⟩,⟨(R u45 Z2393 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3644⟩,⟨⟨Z343,Z5257,Z343,Z343⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5723,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2757 u56 56),Z6918,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3880⟩,⟨⟨(R u80 Z755 80),(R Z5358 u84 84),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1963,Z5998,Z1963,Z1963⟩,⟨(R u124 Z3026 124),(R Z7500 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩,Z4319⟩,⟨⟨(R u24 Z1154 24),Z5462,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2198,Z6362,Z2198,Z2198⟩,Z3327,Z4488⟩⟩,⟨⟨⟨Z88,Z4707,Z88,Z88⟩,⟨(R u93 Z1494 93),(R Z5598 u100 100),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6735,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3716⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z5279,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R Z1763 u114 114),Z5752,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2807,Z7039,Z2807,Z2807⟩,Z4210⟩,⟨⟨Z883,(R Z5384 u84 84),Z883,Z883⟩,⟨Z1993,Z6062,Z1993,Z1993⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7578 u92 92),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩,Z4365⟩,⟨⟨(R u24 (R u8 Z1215 8) 24),(R Z5486 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R Z2240 u108 108),Z6420,(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3427,Z4526⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5209,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1527 93),Z5641,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2505 49),(R Z6811 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3763⟩,⟨⟨Z512,(R Z5315 u84 84),Z512,Z512⟩,⟨Z1825,(R Z5788 u100 100),Z1825,Z1825⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7127 u64 64) u92 92),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,Z4235⟩,⟨⟨(R u24 Z990 24),(R Z5417 u84 84),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u8 Z2048 8),Z6132,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z3235 u64 64),(R (R Z7711 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩,Z4395⟩,⟨⟨Z1323,Z5514,Z1323,Z1323⟩,⟨(R u109 Z2318 109),Z6534,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3489,(R Z4555 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,(R Z5544 u100 100),Z1370,Z1370⟩,⟨(R u109 Z2356 109),Z6596,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3614⟩,⟨⟨Z292,Z5234,Z292,Z292⟩,⟨(R u93 Z1590 93),Z5707,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2688 49),(R Z6880 u64 64),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3854⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5339 u84 84),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1937,Z5868,Z1937,Z1937⟩,⟨(R u124 Z2984 124),(R Z7291 u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩,(R Z4288 u84 84)⟩,⟨⟨(R u24 Z1107 24),(R Z5444 u100 100),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2158,Z6240,Z2158,Z2158⟩,⟨(R u120 Z3305 120),(R Z7801 u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩,Z4467⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1476 29),Z5571,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2397 45),Z6676,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3651⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z5261,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5727 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2768,(R Z6952 u108 108),Z2768,Z2768⟩,Z3884⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R Z5365 u84 84) u103 103),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1969,Z6010,Z1969,Z1969⟩,⟨(R u124 Z3032 124),Z7523,(R u124 Z3032 124),(R u124 Z3032 124)⟩,(R Z4331 u100 100)⟩,⟨⟨Z1193,(R Z5466 u100 100),Z1193,Z1193⟩,⟨Z2209,Z6382,Z2209,Z2209⟩,Z3335,Z4507⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5193 u84 84),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1499 93),Z5602,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u80 Z2470 80),(R Z6741 u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3732⟩,⟨⟨Z455,(R Z5287 u103 103),Z455,Z455⟩,⟨Z1782,(R Z5759 u100 100),Z1782,Z1782⟩,⟨(R u120 Z2822 120),(R Z7061 u108 108),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z4216 u100 100)⟩,⟨⟨Z926,(R (R Z5390 u84 84) u103 103),Z926,Z926⟩,⟨Z2001,(R Z6074 u108 108),Z2001,Z2001⟩,⟨Z3158,(R Z7604 u64 64),Z3158,Z3158⟩,Z4371⟩,⟨⟨Z1278,Z5493,Z1278,Z1278⟩,⟨Z2247,Z6444,Z2247,Z2247⟩,Z3452,Z4531⟩⟩,⟨⟨⟨(R u8 Z160 8),(R Z5214 u103 103),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u93 Z1533 93),(R Z5655 u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2520 113),(R Z6831 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3769⟩,⟨⟨(R Z535 u12 12),(R (R Z5319 u84 84) u103 103),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1833,Z5800,Z1833,Z1833⟩,⟨(R u113 Z2921 113),(R Z7136 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4250⟩,⟨⟨(R u24 Z995 24),Z5422,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u45 Z2084 45),(R Z6142 u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3260,(R (R Z7731 u64 64) u92 92),Z3260,Z3260⟩,Z4415⟩,⟨⟨Z1332,(R Z5522 u100 100),Z1332,Z1332⟩,⟨(R u109 Z2322 109),(R Z6542 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3498,(R Z4563 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4583 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1351,Z5531,Z1351,Z1351⟩,⟨(R u109 Z2328 109),Z6556,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3519⟩,⟨⟨(R u1 Z201 1),Z5221,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u29 Z1556 29),(R Z5667 u100 100),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3814⟩,⟨⟨(R u76 Z542 76),(R Z5326 u84 84),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u45 Z1885 45),Z5816,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2952,(R Z7151 u64 64),Z2952,Z2952⟩,(R Z4258 u84 84)⟩,⟨⟨(R u24 Z1006 24),Z5429,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z2122 109),(R Z6168 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3293,(R Z7747 u64 64),Z3293,Z3293⟩,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4627 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1408 u92 92),Z5553,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2363 109),(R Z6604 u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3632⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z5245,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1595 93),(R Z5712 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2720 113),(R Z6890 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3873⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z5345 u84 84),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1948,Z5976,Z1948,Z1948⟩,⟨Z2999,(R (R Z7352 u64 64) u92 92),Z2999,Z2999⟩,(R Z4306 u84 84)⟩,⟨⟨Z1140,Z5453,Z1140,Z1140⟩,⟨(R Z2185 u108 108),Z6260,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,(R (R Z7826 u64 64) u108 108),Z3318,Z3318⟩,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4675,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1487 93),Z5580,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6712 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3672⟩,⟨⟨(R u8 Z357 8),(R (R Z5269 u100 100) u103 103),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1735,Z5736,Z1735,Z1735⟩,⟨Z2780,(R Z7000 u64 64),Z2780,Z2780⟩,(R Z4192 u84 84)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5372 u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1975,Z6030,Z1975,Z1975⟩,⟨(R u124 Z3079 124),Z7537,(R u124 Z3079 124),(R u124 Z3079 124)⟩,(R Z4338 u103 103)⟩,⟨⟨(R Z1199 u88 88),Z5475,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2229,(R Z6398 u64 64),Z2229,Z2229⟩,Z3357,Z4518⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5199 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u29 Z1504 29),(R Z5612 u100 100),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2482 u108 108),Z6796,(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3739⟩,⟨⟨(R Z483 u12 12),Z5297,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R Z5767 u100 100) u103 103),(R (R (R Z1814 u100 100) u103 103) u115 115),(R (R (R Z1814 u100 100) u103 103) u115 115)⟩,⟨(R u120 Z2869 120),Z7087,(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4223 u103 103)⟩,⟨⟨Z959,(R Z5401 u84 84),Z959,Z959⟩,⟨Z2032,(R Z6100 u64 64),Z2032,Z2032⟩,⟨Z3206,(R Z7689 u92 92),Z3206,Z3206⟩,Z4380⟩,⟨⟨(R u93 Z1293 93),Z5502,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2303 45),(R Z6500 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3460,Z4546⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4595,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1355 u92 92),Z5535,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2332 45),Z6570,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3575⟩,⟨⟨Z247,(R Z5225 u100 100),Z247,Z247⟩,⟨(R u29 Z1567 29),Z5673,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2587 49),(R Z6856 u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3821⟩,⟨⟨(R u76 Z546 76),(R (R Z5330 u84 84) u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u109 Z1906 109),(R Z5827 u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2965,(R (R Z7247 u64 64) u92 92),Z2965,Z2965⟩,(R Z4267 u84 84)⟩,⟨⟨(R u93 Z1077 93),Z5434,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2145,(R Z6190 u92 92),Z2145,Z2145⟩,⟨(R u124 Z3297 124),(R Z7767 u64 64),(R u124 Z3297 124),(R u124 Z3297 124)⟩,Z4443⟩⟩,⟨⟨⟨Z35,(R Z4643 u103 103),Z35,Z35⟩,⟨Z1414,(R Z5560 u103 103),Z1414,Z1414⟩,⟨(R u45 Z2384 45),(R Z6628 u64 64),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3639⟩,⟨⟨(R u8 Z310 8),Z5249,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1659,Z5718,Z1659,Z1659⟩,⟨Z2743,(R Z6894 u108 108),Z2743,Z2743⟩,Z3877⟩,⟨⟨Z724,(R Z5352 u84 84),Z724,Z724⟩,⟨Z1956,Z5992,Z1956,Z1956⟩,⟨Z3019,(R (R Z7382 u64 64) u108 108),Z3019,Z3019⟩,Z4314⟩,⟨⟨(R Z1145 u88 88),Z5457,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2189,(R Z6292 u64 64),Z2189,Z2189⟩,⟨Z3324,(R Z7847 u64 64),Z3324,Z3324⟩,(R Z4482 u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4692,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1491 93),Z5592,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2440,Z6723,Z2440,Z2440⟩,Z3708⟩,⟨⟨(R u8 Z366 8),(R Z5276 u100 100),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1759 u100 100) u114 114),Z5742,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2804,(R Z7009 u108 108),Z2804,Z2804⟩,Z4199⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5380 u84 84) u100 100),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1984,Z6048,Z1984,Z1984⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7545 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩,Z4345⟩,⟨⟨(R u24 (R u8 Z1207 8) 24),(R Z5481 u103 103),(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R Z2237 u108 108),(R Z6408 u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3417,(R Z4522 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5206 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5631 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u49 Z2499 49),(R Z6805 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3759⟩,⟨⟨(R u76 Z500 76),Z5312,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1820,(R Z5777 u100 100),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2877 116) 120),(R Z7106 u64 64),(R u120 (R u116 Z2877 116) 120),(R u120 (R u116 Z2877 116) 120)⟩,Z4228⟩,⟨⟨(R (R Z985 u84 84) u115 115),(R Z5407 u84 84),(R (R Z985 u84 84) u115 115),(R (R Z985 u84 84) u115 115)⟩,⟨Z2041,Z6118,Z2041,Z2041⟩,⟨Z3211,(R (R Z7698 u92 92) u108 108),Z3211,Z3211⟩,(R Z4390 u103 103)⟩,⟨⟨Z1317,(R Z5511 u100 100),Z1317,Z1317⟩,⟨(R u109 Z2315 109),(R Z6524 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3465,Z4550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1360,Z5541,Z1360,Z1360⟩,⟨(R u45 Z2337 45),Z6582,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3591⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z5229,(R u14 (R u8 Z262 8) 14),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u93 Z1581 93),(R Z5685 u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2591 49),(R Z6865 u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3847⟩,⟨⟨Z564,(R Z5334 u84 84),Z564,Z564⟩,⟨Z1927,Z5855,Z1927,Z1927⟩,⟨(R u124 Z2976 124),(R Z7265 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4280 u84 84)⟩,⟨⟨Z1095,Z5441,Z1095,Z1095⟩,⟨Z2152,Z6224,Z2152,Z2152⟩,⟨(R u124 Z3302 124),(R Z7790 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4651,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1437 u12 12) u60 60),Z5566,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2394 45),(R (R Z6651 u64 64) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3645⟩,⟨⟨(R Z347 u72 72),(R Z5258 u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5724,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u120 Z2762 120),Z6924,(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3881⟩,⟨⟨(R u80 Z757 80),(R Z5361 u84 84),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1966,Z6000,Z1966,Z1966⟩,⟨(R u124 Z3028 124),(R Z7514 u92 92),(R u124 Z3028 124),(R u124 Z3028 124)⟩,Z4322⟩,⟨⟨(R u24 Z1155 24),Z5463,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2199,Z6370,Z2199,Z2199⟩,Z3328,Z4491⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4730,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1495 93),Z5599,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6738,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3719⟩,⟨⟨(R u1 Z408 1),Z5283,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1765,(R (R Z5753 u100 100) u103 103),Z1765,Z1765⟩,⟨(R Z2810 u56 56),Z7054,(R Z2810 u56 56),(R Z2810 u56 56)⟩,Z4211⟩,⟨⟨Z905,(R Z5385 u84 84),Z905,Z905⟩,⟨Z1996,Z6064,Z1996,Z1996⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7580 u92 92),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩,Z4366⟩,⟨⟨(R u24 (R u8 Z1218 8) 24),(R Z5487 u103 103),(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2241,(R Z6424 u108 108),Z2241,Z2241⟩,Z3428,Z4527⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5211,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1528 93),Z5652,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2515 113),(R Z6817 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3764⟩,⟨⟨Z531,(R Z5316 u84 84),Z531,Z531⟩,⟨Z1827,(R Z5790 u103 103),Z1827,Z1827⟩,⟨Z2893,Z7128,Z2893,Z2893⟩,Z4246⟩,⟨⟨Z991,Z5418,Z991,Z991⟩,⟨(R u120 Z2070 120),Z6134,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3237,(R (R (R Z7717 u64 64) u92 92) u108 108),Z3237,Z3237⟩,Z4402⟩,⟨⟨Z1327,Z5516,Z1327,Z1327⟩,⟨(R u109 Z2319 109),Z6536,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3491,(R Z4556 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4619,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1380,(R Z5545 u100 100),Z1380,Z1380⟩,⟨(R u109 Z2357 109),(R Z6598 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3615⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z5236,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1591 93),(R Z5708 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2693 49),(R Z6882 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3856⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5341 u84 84),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1940,Z5954,Z1940,Z1940⟩,⟨(R u124 Z2985 124),Z7311,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4292 u84 84)⟩,⟨⟨(R u24 Z1108 24),Z5447,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2159,Z6244,Z2159,Z2159⟩,⟨Z3306,(R (R Z7802 u64 64) u108 108),Z3306,Z3306⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5572,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2398 45),(R Z6687 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3656⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z5262,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5730 u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2770,(R (R Z6991 u64 64) u92 92),Z2770,Z2770⟩,Z3885⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z5366 u84 84),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1971,Z6014,Z1971,Z1971⟩,⟨(R u124 Z3035 124),(R Z7524 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩,(R Z4332 u100 100)⟩,⟨⟨(R Z1195 u88 88),(R Z5468 u100 100),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2210,Z6384,Z2210,Z2210⟩,Z3337,Z4510⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5194 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1500,Z5603,Z1500,Z1500⟩,⟨(R u80 Z2471 80),Z6744,(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3733⟩,⟨⟨Z459,(R Z5290 u103 103),Z459,Z459⟩,⟨Z1783,(R Z5760 u100 100),Z1783,Z1783⟩,⟨Z2828,Z7082,Z2828,Z2828⟩,Z4218⟩,⟨⟨(R (R Z932 u84 84) u114 114),(R (R Z5391 u84 84) u103 103),(R (R Z932 u84 84) u114 114),(R (R Z932 u84 84) u114 114)⟩,⟨Z2002,Z6082,Z2002,Z2002⟩,⟨(R Z3181 u64 64),(R Z7605 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩,Z4372⟩,⟨⟨(R u93 Z1281 93),Z5494,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2253,(R Z6448 u64 64),Z2253,Z2253⟩,Z3454,Z4532⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5215,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1535 93),Z5656,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R Z6838 u64 64) u92 92),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,Z3773⟩,⟨⟨(R Z536 u12 12),(R Z5320 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1836,Z5801,Z1836,Z1836⟩,⟨(R u113 Z2927 113),Z7137,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4251⟩,⟨⟨Z997,(R Z5423 u103 103),Z997,Z997⟩,⟨(R u109 Z2110 109),Z6150,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3261,Z7733,Z3261,Z3261⟩,Z4416⟩,⟨⟨Z1341,Z5525,Z1341,Z1341⟩,⟨(R u109 Z2323 109),(R Z6544 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3500,(R Z4564 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4584 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1352,(R Z5532 u100 100),Z1352,Z1352⟩,⟨Z2329,(R Z6566 u64 64),Z2329,Z2329⟩,Z3525⟩,⟨⟨(R u1 Z207 1),Z5222,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1557 29),(R Z5670 u100 100),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2531 49),Z6848,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3816⟩,⟨⟨(R u76 Z543 76),(R Z5327 u84 84),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u45 Z1886 45),(R Z5821 u103 103),(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2953,(R (R Z7157 u64 64) u108 108),Z2953,Z2953⟩,(R Z4260 u84 84)⟩,⟨⟨Z1065,Z5430,Z1065,Z1065⟩,⟨(R u109 Z2128 109),Z6172,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3294,(R (R Z7753 u64 64) u108 108),Z3294,Z3294⟩,(R Z4432 u100 100)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4628 u103 103),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1409 u92 92),Z5554,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2381 u78 78),Z6610,(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3633⟩,⟨⟨Z300,Z5246,Z300,Z300⟩,⟨Z1606,(R Z5715 u100 100),Z1606,Z1606⟩,⟨Z2731,Z6891,Z2731,Z2731⟩,Z3874⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R Z5346 u84 84),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1949,Z5978,Z1949,Z1949⟩,⟨Z3011,(R Z7369 u64 64),Z3011,Z3011⟩,(R Z4307 u84 84)⟩,⟨⟨(R Z1142 u88 88),(R Z5454 u100 100),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2186 u108 108),(R Z6268 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R (R Z7829 u64 64) u108 108),Z3319,Z3319⟩,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4686,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1488 93),Z5586,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),Z6713,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3675⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z5270 u100 100),(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨Z1736,Z5737,Z1736,Z1736⟩,⟨Z2787,Z7001,Z2787,Z2787⟩,Z4194⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5373 u84 84) u100 100),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1976,Z6034,Z1976,Z1976⟩,⟨(R u124 (R u116 Z3080 116) 124),(R Z7538 u64 64),(R u124 (R u116 Z3080 116) 124),(R u124 (R u116 Z3080 116) 124)⟩,(R Z4340 u103 103)⟩,⟨⟨Z1200,Z5476,Z1200,Z1200⟩,⟨Z2232,(R Z6399 u64 64),Z2232,Z2232⟩,Z3392,Z4519⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5200 u84 84) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1505 29),(R Z5616 u100 100),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2493 49),Z6797,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3741⟩,⟨⟨(R u76 Z488 76),Z5298,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5768 u100 100),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨(R u120 (R u116 Z2871 116) 120),(R Z7088 u108 108),(R u120 (R u116 Z2871 116) 120),(R u120 (R u116 Z2871 116) 120)⟩,(R Z4224 u103 103)⟩,⟨⟨Z960,(R Z5402 u84 84),Z960,Z960⟩,⟨(R u8 Z2034 8),Z6102,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z3207,(R (R Z7690 u92 92) u108 108),Z3207,Z3207⟩,(R Z4384 u100 100)⟩,⟨⟨(R u93 Z1299 93),Z5508,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z6502 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3462,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4599,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1356 u92 92),Z5536,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6572,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3581⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z5226,(R u14 (R u8 Z249 8) 14),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u29 Z1568 29),Z5674,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2588 49),Z6861,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3823⟩,⟨⟨(R u76 Z547 76),(R Z5331 u84 84),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u109 Z1917 109),(R Z5837 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z2970 u60 60),(R Z7256 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4270 u84 84)⟩,⟨⟨(R u93 Z1082 93),(R Z5435 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2146,(R Z6192 u92 92),Z2146,Z2146⟩,⟨(R u120 Z3298 120),(R Z7769 u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩,Z4444⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4644 u103 103),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1415,(R Z5561 u103 103),Z1415,Z1415⟩,⟨(R u45 Z2385 45),(R Z6634 u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3641⟩,⟨⟨Z320,Z5253,Z320,Z320⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5719,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2751,(R Z6900 u64 64),Z2751,Z2751⟩,Z3878⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R Z5354 u84 84),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1957,Z5994,Z1957,Z1957⟩,⟨(R Z3021 u60 60),(R Z7490 u92 92),(R Z3021 u60 60),(R Z3021 u60 60)⟩,Z4316⟩,⟨⟨(R Z1147 u88 88),Z5458,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2192,Z6350,Z2192,Z2192⟩,Z3325,Z4486⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4703,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1492 93),Z5593,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R Z2456 u64 64),(R Z6724 u108 108),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3710⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R Z5277 u103 103),(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨(R (R Z1761 u100 100) u114 114),Z5745,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2805,(R Z7015 u64 64),Z2805,Z2805⟩,Z4200⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5381 u84 84) u100 100),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1987,Z6050,Z1987,Z1987⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7550 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩,Z4351⟩,⟨⟨(R u24 (R u8 Z1209 8) 24),(R Z5482 u103 103),(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R Z2238 u108 108),Z6410,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3418,(R Z4523 u103 103)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5207 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1509 29),Z5637,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2500 49),Z6808,(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3761⟩,⟨⟨(R u76 Z501 76),(R Z5313 u84 84),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1822,(R Z5778 u100 100),Z1822,Z1822⟩,⟨(R u120 (R u116 Z2878 116) 120),(R Z7119 u92 92),(R u120 (R u116 Z2878 116) 120),(R u120 (R u116 Z2878 116) 120)⟩,Z4231⟩,⟨⟨(R (R Z986 u84 84) u115 115),(R Z5410 u84 84),(R (R Z986 u84 84) u115 115),(R (R Z986 u84 84) u115 115)⟩,⟨(R u8 Z2043 8),(R Z6126 u92 92),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R Z3232 u64 64),(R (R Z7704 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4392 u103 103)⟩,⟨⟨Z1321,Z5512,Z1321,Z1321⟩,⟨(R u109 Z2316 109),(R Z6528 u92 92),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3467,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1368,(R Z5542 u100 100),Z1368,Z1368⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6584,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3595⟩,⟨⟨(R u14 Z267 14),Z5230,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1582 93),Z5691,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2682 49),(R (R Z6868 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3848⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5335 u84 84),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨Z1934,Z5856,Z1934,Z1934⟩,⟨Z2978,(R Z7271 u64 64),Z2978,Z2978⟩,(R (R Z4282 u84 84) u103 103)⟩,⟨⟨(R u24 Z1099 24),Z5442,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2156,Z6228,Z2156,Z2156⟩,⟨(R u124 Z3303 124),(R Z7793 u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩,Z4463⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4652,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u29 Z1468 29),Z5567,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2395 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3647⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z5259,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5725 u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u120 Z2763 120),Z6950,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3882⟩,⟨⟨(R u80 Z759 80),(R (R Z5363 u84 84) u100 100),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1967,(R Z6002 u108 108),Z1967,Z1967⟩,⟨(R u124 Z3029 124),(R (R Z7521 u64 64) u92 92),(R u124 Z3029 124),(R u124 Z3029 124)⟩,Z4326⟩,⟨⟨(R u24 Z1158 24),(R Z5464 u100 100),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2203,Z6372,Z2203,Z2203⟩,Z3331,Z4495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4731,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1496 93),(R Z5600 u103 103),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6739,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3726⟩,⟨⟨(R u65 Z441 65),Z5284,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1770,(R Z5754 u100 100),Z1770,Z1770⟩,⟨(R u120 Z2815 120),Z7059,(R u120 Z2815 120),(R u120 Z2815 120)⟩,Z4212⟩,⟨⟨Z906,(R Z5388 u84 84),Z906,Z906⟩,⟨Z1998,Z6066,Z1998,Z1998⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7587 u64 64) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩,Z4367⟩,⟨⟨Z1254,Z5489,Z1254,Z1254⟩,⟨Z2243,Z6430,Z2243,Z2243⟩,Z3430,Z4528⟩⟩,⟨⟨⟨Z139,(R Z5212 u100 100),Z139,Z139⟩,⟨(R u93 Z1530 93),(R Z5653 u100 100),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2516 113),(R Z6829 u92 92),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3765⟩,⟨⟨Z532,(R (R Z5317 u84 84) u100 100),Z532,Z532⟩,⟨Z1829,(R Z5795 u103 103),Z1829,Z1829⟩,⟨(R u49 Z2895 49),Z7129,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4247⟩,⟨⟨Z992,Z5419,Z992,Z992⟩,⟨(R (R (R Z2078 u72 72) u100 100) u103 103),Z6136,(R (R (R Z2078 u72 72) u100 100) u103 103),(R (R (R Z2078 u72 72) u100 100) u103 103)⟩,⟨Z3258,(R (R Z7726 u64 64) u92 92),Z3258,Z3258⟩,Z4403⟩,⟨⟨Z1328,Z5520,Z1328,Z1328⟩,⟨(R u109 Z2320 109),Z6538,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3495,(R (R Z4559 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4620,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1383,(R Z5549 u100 100),Z1383,Z1383⟩,⟨(R u109 Z2358 109),(R Z6599 u64 64),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3618⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R Z5237 u100 100),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1592 93),(R (R Z5709 u100 100) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2708 113),Z6884,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5342 u84 84) u100 100),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u124 Z2988 124),Z7312,(R u124 Z2988 124),(R u124 Z2988 124)⟩,(R Z4294 u84 84)⟩,⟨⟨(R u24 Z1111 24),Z5448,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2182,(R Z6250 u92 92),Z2182,Z2182⟩,⟨(R u124 (R u120 Z3307 120) 124),(R Z7811 u64 64),(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩,Z4470⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4667,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1484 93),Z5575,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2409 109),(R Z6688 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3661⟩,⟨⟨(R Z352 u103 103),Z5266,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1712,(R Z5731 u103 103),Z1712,Z1712⟩,⟨(R u120 Z2774 120),Z6992,(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3886⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z5367 u84 84),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1972,Z6016,Z1972,Z1972⟩,⟨Z3037,(R Z7530 u64 64),Z3037,Z3037⟩,Z4334⟩,⟨⟨(R Z1196 u88 88),(R Z5472 u100 100),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2211,Z6386,Z2211,Z2211⟩,Z3339,(R Z4514 u100 100)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5195 u84 84),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1501 29),Z5606,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u80 Z2476 80),(R Z6747 u64 64),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3735⟩,⟨⟨(R u14 Z465 14),(R Z5291 u103 103),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1788,(R (R Z5761 u100 100) u103 103),Z1788,Z1788⟩,⟨(R (R Z2839 u103 103) u115 115),(R Z7084 u92 92),(R (R Z2839 u103 103) u115 115),(R (R Z2839 u103 103) u115 115)⟩,Z4219⟩,⟨⟨(R (R Z933 u84 84) u114 114),(R (R Z5392 u84 84) u103 103),(R (R Z933 u84 84) u114 114),(R (R Z933 u84 84) u114 114)⟩,⟨Z2003,Z6084,Z2003,Z2003⟩,⟨(R Z3182 u64 64),(R Z7611 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩,Z4374⟩,⟨⟨(R u93 Z1286 93),Z5497,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6494 u92 92),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3455,Z4534⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z5216,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1553,Z5658,Z1553,Z1553⟩,⟨(R u49 Z2527 49),Z6839,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3774⟩,⟨⟨(R Z537 u12 12),(R Z5321 u84 84),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1840,Z5802,Z1840,Z1840⟩,⟨(R u113 Z2933 113),(R Z7138 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4252⟩,⟨⟨(R u24 Z1000 24),Z5424,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z2115 109),Z6154,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3263,(R Z7734 u108 108),Z3263,Z3263⟩,Z4424⟩,⟨⟨Z1342,Z5526,Z1342,Z1342⟩,⟨(R u109 Z2324 109),Z6550,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3503,(R Z4568 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4591 u103 103),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1353,Z5533,Z1353,Z1353⟩,⟨(R u45 Z2330 45),(R Z6567 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3555⟩,⟨⟨(R u65 Z221 65),Z5223,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1565 29),(R Z5671 u100 100),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2532 49),(R Z6849 u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3817⟩,⟨⟨(R u76 Z544 76),(R Z5328 u84 84),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1894,(R Z5823 u103 103),Z1894,Z1894⟩,⟨Z2963,Z7180,Z2963,Z2963⟩,(R Z4262 u84 84)⟩,⟨⟨(R u93 Z1070 93),Z5432,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2133,Z6180,Z2133,Z2133⟩,⟨(R u124 (R u120 Z3295 120) 124),(R Z7762 u64 64),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩,Z4435⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4631 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1410 u92 92),Z5558,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2382,(R Z6626 u64 64),Z2382,Z2382⟩,Z3635⟩,⟨⟨(R u8 Z308 8),Z5247,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5716 u100 100),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2734,Z6892,Z2734,Z2734⟩,Z3875⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z5347 u84 84),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1950,(R Z5986 u92 92),Z1950,Z1950⟩,⟨Z3016,(R Z7370 u108 108),Z3016,Z3016⟩,(R Z4308 u84 84)⟩,⟨⟨(R Z1143 u88 88),Z5455,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2187,Z6274,Z2187,Z2187⟩,⟨Z3320,(R (R Z7831 u64 64) u108 108),Z3320,Z3320⟩,Z4479⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4687,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1489 93),Z5587,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2424 109),Z6721,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3680⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z5271 u100 100),(R u24 (R u8 Z363 8) 24),(R u24 (R u8 Z363 8) 24)⟩,⟨Z1737,Z5738,Z1737,Z1737⟩,⟨Z2801,(R Z7002 u108 108),Z2801,Z2801⟩,Z4196⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5374 u84 84) u100 100) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1978,Z6038,Z1978,Z1978⟩,⟨(R u124 (R u116 Z3083 116) 124),(R Z7539 u108 108),(R u124 (R u116 Z3083 116) 124),(R u124 (R u116 Z3083 116) 124)⟩,Z4343⟩,⟨⟨(R u24 Z1203 24),Z5479,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2235,(R Z6400 u64 64),Z2235,Z2235⟩,Z3393,Z4520⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5202 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5620,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u49 Z2495 49),Z6798,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3756⟩,⟨⟨(R u76 Z489 76),Z5301,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R (R Z1817 u103 103) u115 115),(R Z5772 u100 100),(R (R Z1817 u103 103) u115 115),(R (R Z1817 u103 103) u115 115)⟩,⟨(R u120 (R u116 Z2872 116) 120),Z7098,(R u120 (R u116 Z2872 116) 120),(R u120 (R u116 Z2872 116) 120)⟩,Z4226⟩,⟨⟨Z979,(R Z5403 u84 84),Z979,Z979⟩,⟨(R u8 Z2037 8),Z6106,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z3208,(R (R Z7696 u64 64) u92 92),Z3208,Z3208⟩,Z4387⟩,⟨⟨Z1304,Z5509,Z1304,Z1304⟩,⟨(R u109 Z2313 109),(R Z6504 u92 92),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3463,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4602,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1357 u92 92),Z5537,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2335 45),(R Z6574 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3582⟩,⟨⟨(R u14 (R u8 Z258 8) 14),(R Z5227 u103 103),(R u14 (R u8 Z258 8) 14),(R u14 (R u8 Z258 8) 14)⟩,⟨(R u29 Z1569 29),Z5679,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2589 49),(R Z6862 u64 64),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3824⟩,⟨⟨(R u76 Z548 76),(R (R Z5332 u84 84) u103 103),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R Z1920 u103 103),Z5841,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2973 124),Z7257,(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4272 u84 84)⟩,⟨⟨(R u93 Z1083 93),Z5436,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2150,Z6198,Z2150,Z2150⟩,⟨(R u120 Z3299 120),(R Z7775 u64 64),(R u120 Z3299 120),(R u120 Z3299 120)⟩,Z4447⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4647 u103 103),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1418,(R Z5564 u103 103),Z1418,Z1418⟩,⟨(R u45 Z2386 45),(R Z6648 u108 108),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3642⟩,⟨⟨Z340,Z5256,Z340,Z340⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5720,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2754,(R Z6906 u92 92),Z2754,Z2754⟩,Z3879⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5355 u84 84) u103 103),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1962,Z5996,Z1962,Z1962⟩,⟨(R Z3023 u60 60),Z7493,(R Z3023 u60 60),(R Z3023 u60 60)⟩,Z4318⟩,⟨⟨Z1148,Z5459,Z1148,Z1148⟩,⟨Z2197,(R Z6360 u92 92),Z2197,Z2197⟩,Z3326,Z4487⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4706,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1493 93),Z5597,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R Z2457 u16 16),(R Z6730 u64 64),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3715⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z5278,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5746,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2806,(R (R Z7021 u64 64) u108 108),Z2806,Z2806⟩,Z4203⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5382 u84 84) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1989,(R Z6058 u92 92),Z1989,Z1989⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z7551 u64 64) u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩,Z4362⟩,⟨⟨(R u24 (R u8 Z1213 8) 24),(R Z5483 u103 103),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2239 u108 108),Z6412,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3422,(R Z4524 u103 103)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5208,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5638,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2502 49),Z6810,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3762⟩,⟨⟨(R Z510 u78 78),(R Z5314 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1823,(R Z5782 u100 100),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2883 116) 120),(R (R Z7121 u92 92) u108 108),(R u120 (R u116 Z2883 116) 120),(R u120 (R u116 Z2883 116) 120)⟩,Z4232⟩,⟨⟨(R Z988 u115 115),(R Z5411 u84 84),(R Z988 u115 115),(R Z988 u115 115)⟩,⟨(R u8 Z2045 8),Z6130,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R Z3234 u64 64),(R (R Z7705 u92 92) u108 108),(R Z3234 u64 64),(R Z3234 u64 64)⟩,Z4393⟩,⟨⟨Z1322,(R Z5513 u103 103),Z1322,Z1322⟩,⟨(R u109 Z2317 109),(R (R Z6532 u64 64) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3488,Z4552⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4615,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1369,(R (R Z5543 u100 100) u103 103),Z1369,Z1369⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6588,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,Z3613⟩,⟨⟨Z283,Z5233,Z283,Z283⟩,⟨(R u93 Z1583 93),Z5701,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2687 49),(R Z6877 u64 64),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3853⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z5338 u84 84),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1936,Z5862,Z1936,Z1936⟩,⟨Z2979,(R (R Z7277 u64 64) u108 108),Z2979,Z2979⟩,(R (R Z4284 u84 84) u103 103)⟩,⟨⟨Z1105,Z5443,Z1105,Z1105⟩,⟨Z2157,(R Z6232 u64 64),Z2157,Z2157⟩,⟨(R u120 Z3304 120),(R Z7795 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩,Z4465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4655,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1472 29),Z5570,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2396 45),Z6674,(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3649⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z5260 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5726 u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u120 Z2764 120),Z6951,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3883⟩,⟨⟨Z776,(R Z5364 u84 84),Z776,Z776⟩,⟨Z1968,(R Z6004 u108 108),Z1968,Z1968⟩,⟨(R u124 Z3031 124),Z7522,(R u124 Z3031 124),(R u124 Z3031 124)⟩,Z4328⟩,⟨⟨Z1161,(R (R Z5465 u100 100) u103 103),Z1161,Z1161⟩,⟨Z2205,(R Z6376 u108 108),Z2205,Z2205⟩,Z3333,Z4506⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4732,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1497 93),Z5601,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6740,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3729⟩,⟨⟨(R u65 Z447 65),(R Z5285 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1772,(R Z5755 u100 100),Z1772,Z1772⟩,⟨(R u120 Z2817 120),Z7060,(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z4215 u100 100)⟩,⟨⟨Z907,(R Z5389 u84 84),Z907,Z907⟩,⟨Z1999,Z6070,Z1999,Z1999⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7596 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩,Z4368⟩,⟨⟨(R u29 Z1255 29),Z5492,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2244,Z6434,Z2244,Z2244⟩,Z3451,Z4530⟩⟩,⟨⟨⟨Z141,Z5213,Z141,Z141⟩,⟨(R u93 Z1531 93),Z5654,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R Z6830 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3767⟩,⟨⟨(R Z533 u12 12),(R Z5318 u84 84),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1831,Z5797,Z1831,Z1831⟩,⟨(R u49 Z2901 49),(R Z7130 u108 108),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z4248⟩,⟨⟨(R u24 Z994 24),Z5420,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z2083,Z6138,Z2083,Z2083⟩,⟨Z3259,(R (R Z7729 u64 64) u92 92),Z3259,Z3259⟩,Z4414⟩,⟨⟨Z1330,Z5521,Z1330,Z1330⟩,⟨(R u109 Z2321 109),Z6540,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3496,(R (R Z4560 u100 100) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4623 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1406,(R Z5550 u100 100),Z1406,Z1406⟩,⟨(R u109 Z2360 109),(R Z6600 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3619⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R Z5239 u103 103),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1593 93),(R Z5710 u100 100),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2713 113),Z6885,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3866⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5343 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1946,Z5960,Z1946,Z1946⟩,⟨Z2991,(R Z7313 u108 108),Z2991,Z2991⟩,(R Z4295 u84 84)⟩,⟨⟨Z1114,Z5449,Z1114,Z1114⟩,⟨(R Z2183 u108 108),(R Z6252 u92 92),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 (R u120 Z3308 120) 124),(R Z7816 u64 64),(R u124 (R u120 Z3308 120) 124),(R u124 (R u120 Z3308 120) 124)⟩,Z4471⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4671,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1485 93),Z5576,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2411 109),(R Z6700 u64 64),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3665⟩,⟨⟨(R u8 Z354 8),Z5267,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1723,Z5732,Z1723,Z1723⟩,⟨(R u120 Z2775 120),Z6993,(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3922⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z5368 u84 84),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1973,(R Z6026 u64 64),Z1973,Z1973⟩,⟨Z3044,Z7531,Z3044,Z3044⟩,Z4335⟩,⟨⟨(R Z1197 u88 88),(R Z5473 u103 103),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2212,Z6392,Z2212,Z2212⟩,Z3341,(R Z4515 u100 100)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5197 u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1502 29),Z5607,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u80 Z2477 80),Z6771,(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3737⟩,⟨⟨(R u14 Z466 14),Z5293,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1789,(R (R Z5762 u100 100) u103 103),Z1789,Z1789⟩,⟨(R u120 (R u116 Z2867 116) 120),Z7085,(R u120 (R u116 Z2867 116) 120),(R u120 (R u116 Z2867 116) 120)⟩,Z4220⟩,⟨⟨Z936,(R (R Z5396 u84 84) u103 103),Z936,Z936⟩,⟨Z2030,Z6086,Z2030,Z2030⟩,⟨Z3183,(R (R Z7617 u64 64) u108 108),Z3183,Z3183⟩,Z4378⟩,⟨⟨(R u93 Z1287 93),Z5498,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2297 45),(R Z6496 u92 92),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3456,Z4535⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5217,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1554 29),Z5661,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2528 49),Z6840,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3810⟩,⟨⟨(R u76 Z539 76),(R Z5322 u84 84),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R Z1843 u52 52),Z5806,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2942,(R Z7144 u64 64),Z2942,Z2942⟩,(R Z4254 u84 84)⟩,⟨⟨(R u24 Z1001 24),Z5425,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z2116 109),Z6156,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z3291 124),(R Z7740 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩,Z4426⟩,⟨⟨Z1343,Z5527,Z1343,Z1343⟩,⟨(R u109 Z2325 109),Z6552,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3505,(R Z4572 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22262 ok22262)
