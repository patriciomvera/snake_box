import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s32558 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326217) (lf 1153029269094957112) (lf 57349)) (node (lf 101715094446217) (lf 7896026202248525037592) (lf 101715094446217) (lf 101715094446217)) (node (lf 864792845495992472) (lf 112163071557696) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1810635) (lf 8560172030501967134728) (lf 1810635) (lf 1810635))) (node (node (lf 40134926082057) (lf 3522881) (lf 1153051261475323992) (lf 40134926082057)) (node (lf 1384489) (lf 112160655638556) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702584) (lf 140754333827084) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437))) (node (node (lf 7527046286980775231620) (lf 3383707) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12819226791) (lf 7084369471799921393704) (lf 12819226791) (lf 12819226791)) (node (lf 128107668906183) (lf 1130538757407031332) (lf 128107668906183) (lf 128107668906183)) (node (lf 13429720636300764741676) (lf 7674737329858134196246) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 99516071190661) (lf 109960827043856) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772796967) (lf 100067235512366) (lf 31339772796967) (lf 31339772796967)) (node (lf 123709085524113) (lf 140754334679156) (lf 123709085524113) (lf 123709085524113)) (node (lf 974903) (lf 17181638744) (lf 974903) (lf 974903)))) (node (node (node (lf 2483101701) (lf 3473689) (lf 1153049060304551992) (lf 2483101701)) (node (lf 1269899) (lf 123155503644696) (lf 1269899) (lf 1269899)) (node (lf 1564851) (lf 1671244) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 1153035862943596552) (lf 6241755165) (lf 6241755165))) (node (node (lf 110512261111941) (lf 3178833) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 6420241643651337650206) (lf 92919941079177) (lf 92919941079177)) (node (lf 112713432342661) (lf 1130522263658627092) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676901) (lf 9002749776382260445198) (lf 15906676901) (lf 15906676901))) (node (node (lf 96217938911367) (lf 5829873768000938803216) (lf 96217938911367) (lf 96217938911367)) (node (lf 1581229) (lf 9298059825442386935848) (lf 1581229) (lf 1581229)) (node (lf 1663051) (lf 1130531062167699512) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 118758262374436) (lf 1957999) (lf 1957999))) (node (node (lf 47832447049751) (lf 85772107743256) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015777091735) (lf 7084369478396991160372) (lf 105015777091735) (lf 105015777091735)) (node (lf 65426780905495) (lf 7674512142180183867400) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986815065) (lf 7969741127546529169444) (lf 7986815065) (lf 7986815065)))) (node (node (node (lf 13221666949) (lf 3260709) (lf 8707836088069808390212) (lf 13221666949)) (node (lf 999886538786652302) (lf 92369446043676) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094074909) (lf 1130484879457419272) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 101164465455116) (lf 15101321431) (lf 15101321431))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 15637749897) (lf 7379517371482252951582) (lf 15637749897) (lf 15637749897)) (node (lf 117661167575174) (lf 1130537656955863062) (lf 117661167575174) (lf 117661167575174)) (node (lf 15638257863) (lf 134150351650836) (lf 15638257863) (lf 15638257863))) (node (node (lf 1225023080250834952) (lf 7084306408210998558736) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 1089971177462849682) (lf 7379508371979579588652) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 112713566560397) (lf 1130522267014070342) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919761) (lf 114361557975096) (lf 17248919761) (lf 17248919761))) (node (node (lf 118209782145171) (lf 6715371531134182948888) (lf 118209782145171) (lf 118209782145171)) (node (lf 1515577) (lf 112162266251316) (lf 1515577) (lf 1515577)) (node (lf 9076798002144061571270) (lf 118756383326216) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224719085) (lf 7969876235535350530084) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11208302727) (lf 3277107) (lf 9076770970644182138950) (lf 11208302727)) (node (lf 1368103) (lf 7379508363183486566428) (lf 1368103) (lf 1368103)) (node (lf 4362592303) (lf 1130534357481406472) (lf 4362592303) (lf 4362592303)) (node (lf 9445746397716005191888) (lf 8707601870102859120652) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 95118293049483) (lf 3285391) (lf 95118293049483) (lf 95118293049483)) (node (lf 11611234469) (lf 138549069316126) (lf 11611234469) (lf 11611234469)) (node (lf 57729796874309) (lf 16846258284) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638241449) (lf 108861718052886) (lf 15638241449) (lf 15638241449))) (node (node (lf 12013707411) (lf 95667175669776) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 109962706092076) (lf 103916265447573) (lf 103916265447573)) (node (lf 1712209) (lf 1130533263338471512) (lf 1712209) (lf 1712209)) (node (lf 9224480056519836713138) (lf 118760544075846) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945346057) (lf 7084333434206809341976) (lf 48929945346057) (lf 48929945346057)) (node (lf 3825639449) (lf 109963377180726) (lf 3825639449) (lf 3825639449)) (node (lf 119311441666201) (lf 7969741112153366380552) (lf 119311441666201) (lf 119311441666201)) (node (lf 3162371) (lf 1153022670817132582) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 155659) (lf 3408145) (lf 1153030368606601272) (lf 155659)) (node (lf 828746454143238280) (lf 105563317338136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 516157) (lf 117660629778496) (lf 516157) (lf 516157)) (node (lf 1827019) (lf 7674737322161552801800) (lf 1827019) (lf 1827019))) (node (node (lf 79791760605869319544422404) (lf 3227973) (lf 9003074085033454960744) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 117658213859356) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926223028280) (lf 1130511268139532302) (lf 175926223028280) (lf 175926223028280)) (node (lf 7852630117) (lf 114358739402766) (lf 7852630117) (lf 7852630117))) (node (node (lf 25840603766799) (lf 3506559) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 7896026211044618059816) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 128107132035269) (lf 1130517866820010022) (lf 128107132035269) (lf 128107132035269)) (node (lf 139104127639757) (lf 9002947939163911618582) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 810731505810817156) (lf 9298077826646756917264) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 65424767508503) (lf 105564793733166) (lf 65424767508503) (lf 65424767508503)) (node (lf 1728595) (lf 7305541231908302716936) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 17181769832) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630618117) (lf 3473693) (lf 7674737355146901635140) (lf 4630618117)) (node (lf 121506572181645) (lf 8265105198911463276568) (lf 121506572181645) (lf 121506572181645)) (node (lf 1466539) (lf 138552156323916) (lf 1466539) (lf 1466539)) (node (lf 15101304989) (lf 1153040260990173192) (lf 15101304989) (lf 15101304989))) (node (node (lf 110512261243017) (lf 3424599) (lf 110512261243017) (lf 110512261243017)) (node (lf 15637749927) (lf 94568603549726) (lf 15637749927) (lf 15637749927)) (node (lf 125357748953220) (lf 1130538756333289492) (lf 125357748953220) (lf 125357748953220)) (node (lf 9003074085041038983332) (lf 1153055654555844622) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 783713206245908618) (lf 7526974222785304559632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1384593) (lf 117659019165736) (lf 1384593) (lf 1384593)) (node (lf 128656552321162) (lf 1130538758749208632) (lf 128656552321162) (lf 128656552321162)) (node (lf 16040943791) (lf 134151425392676) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181766) (lf 6346391613663047041048) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 135802102669463) (lf 9297978767246163886132) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804250415315) (lf 6124994647185017716744) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852597305) (lf 9076545771971115532324) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 1006706695) (lf 3227943) (lf 9003056050843736145988) (lf 1006706695)) (node (lf 1351717) (lf 7084324429206577840156) (lf 1351717) (lf 1351717)) (node (lf 8389107741) (lf 1130493675550572552) (lf 8389107741) (lf 8389107741)) (node (lf 53332555800657) (lf 118756651761676) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 24740957888523) (lf 3309923) (lf 24740957888523) (lf 24740957888523)) (node (lf 11745468587) (lf 105563719991326) (lf 11745468587) (lf 11745468587)) (node (lf 1646665) (lf 16845684774) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 7969732111551181389844) (lf 16040911015) (lf 16040911015))) (node (node (lf 114908697059465) (lf 92368640737296) (lf 114908697059465) (lf 114908697059465)) (node (lf 64325255864357) (lf 8264952087519248678956) (lf 64325255864357) (lf 64325255864357)) (node (lf 114912724033677) (lf 1130537660177088582) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105577) (lf 130854232637496) (lf 2105577) (lf 2105577))) (node (node (lf 118209782145159) (lf 92369177608216) (lf 118209782145159) (lf 118209782145159)) (node (lf 3825655861) (lf 123157382692916) (lf 3825655861) (lf 3825655861)) (node (lf 9076798002144061472918) (lf 135249057988616) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445872513900345000124) (lf 8560181053094384680996) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13355835527) (lf 3408183) (lf 1153049061244076102) (lf 13355835527)) (node (lf 10847144912192706764806) (lf 7084369465202851627036) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4228309023) (lf 1130484879725854732) (lf 4228309023) (lf 4228309023)) (node (lf 1153045214564909264) (lf 7674674273965792755724) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112709673787525) (lf 3449251) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218149) (lf 94569274638376) (lf 15906218149) (lf 15906218149)) (node (lf 57729259970569) (lf 16509747227) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726091) (lf 135249997512726) (lf 15906726091) (lf 15906726091))) (node (node (lf 1220629) (lf 7379508356586416799760) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 112161729380396) (lf 134702591025301) (lf 134702591025301)) (node (lf 53331750363153) (lf 140754334449752) (lf 53331750363153) (lf 53331750363153)) (node (lf 8389566517) (lf 17181491270) (lf 8389566517) (lf 8389566517))) (node (node (lf 48932092846101) (lf 7895990173451506008088) (lf 48932092846101) (lf 48932092846101)) (node (lf 3825541145) (lf 112162400469046) (lf 3825541145) (lf 3825541145)) (node (lf 123159866687640) (lf 1153012773199069192) (lf 123159866687640) (lf 123159866687640)) (node (lf 3227907) (lf 9002947947960004640806) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3522833) (lf 9076734934150581715000) (lf 1204357)) (node (lf 972878684850667656) (lf 109961363914776) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516139) (lf 138551351017536) (lf 516139) (lf 516139)) (node (lf 1728667) (lf 9002902895471056437256) (lf 1728667) (lf 1728667))) (node (node (lf 110510650499207) (lf 3162439) (lf 1153056760107286632) (lf 110510650499207)) (node (lf 57728185999397) (lf 9298122869240100470812) (lf 57728185999397) (lf 57728185999397)) (node (lf 17248559289) (lf 1130533258372415502) (lf 17248559289) (lf 17248559289)) (node (lf 7852564517) (lf 135249460641806) (lf 7852564517) (lf 7852564517))) (node (node (lf 9961448974183116652550) (lf 6198790635077291409424) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12953444521) (lf 105564391079976) (lf 12953444521) (lf 12953444521)) (node (lf 128106595131529) (lf 1130534359494672422) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906676909) (lf 1153040261929697302) (lf 15906676909) (lf 15906676909))) (node (node (lf 17044108140563) (lf 123154966773776) (lf 17044108140563) (lf 17044108140563)) (node (lf 93696104730989123407855654) (lf 9298077843139431333934) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14430134419) (lf 7231763262812585050120) (lf 14430134419) (lf 14430134419)) (node (lf 135805928259766) (lf 135255903092846) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 9463472261) (lf 3408159) (lf 1153030369411907652) (lf 9463472261)) (node (lf 990895282651873420) (lf 86871887822876) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 2056347) (lf 2064508) (lf 2056347) (lf 2056347)) (node (lf 1135030266232406172) (lf 1153049057083326472) (lf 1135030266232406172) (lf 1135030266232406172))) (node (node (lf 7379454317793297612932) (lf 3318163) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416524453) (lf 7527055295275178770462) (lf 12416524453) (lf 12416524453)) (node (lf 1468220762355195910) (lf 1130494776001740822) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 7047274535) (lf 7969669061156398088212) (lf 7047274535) (lf 7047274535))) (node (node (lf 9346855575561) (lf 6346391609265000529936) (lf 9346855575561) (lf 9346855575561)) (node (lf 3691421747) (lf 138549740404776) (lf 3691421747) (lf 3691421747)) (node (lf 44535388872717) (lf 1130522266879852612) (lf 44535388872717) (lf 44535388872717)) (node (lf 17248936173) (lf 108862791794726) (lf 17248936173) (lf 17248936173))) (node (node (lf 87421443301511) (lf 7084261376612771282968) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802505322647) (lf 105565196386356) (lf 135802505322647) (lf 135802505322647)) (node (lf 135804250415303) (lf 7969669054559328321544) (lf 135804250415303) (lf 135804250415303)) (node (lf 1693418338057388088) (lf 7969822192339821985828) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 1543626759) (lf 3457321) (lf 7969930297422576746566) (lf 1543626759)) (node (lf 10773348927599370608644) (lf 9297933718055750565916) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 12685058221) (lf 1130512367248523272) (lf 12685058221) (lf 12685058221)) (node (lf 1585320401457315920) (lf 135249326424076) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 42334217707533) (lf 3309929) (lf 42334217707533) (lf 42334217707533)) (node (lf 15772016811) (lf 8265042151815214858270) (lf 15772016811) (lf 15772016811)) (node (lf 40136939708425) (lf 13288824902) (lf 40136939708425) (lf 40136939708425)) (node (lf 9076870068535266164902) (lf 9002839851673342902292) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 14026940557) (lf 6715389541134645952528) (lf 14026940557) (lf 14026940557)) (node (lf 93091568025198314593337364) (lf 100067101294636) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 130305886822541) (lf 1130522267685158992) (lf 130305886822541) (lf 130305886822541)) (node (lf 1990771) (lf 108864805060676) (lf 1990771) (lf 1990771))) (node (node (lf 7896026202252887867526) (lf 6641602569237720039448) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772715033) (lf 7379562420672666271798) (lf 31339772715033) (lf 31339772715033)) (node (lf 53332287348761) (lf 7969732104954111623176) (lf 53332287348761) (lf 53332287348761)) (node (lf 210014640652350) (lf 8781623046772594769956) (lf 210014640652350) (lf 210014640652350)))) (node (node (node (lf 1122313) (lf 3391803) (lf 1153040265822011472) (lf 1122313)) (node (lf 100616656707719) (lf 9297978754052024352796) (lf 100616656707719) (lf 100616656707719)) (node (lf 516127) (lf 1130511268005314572) (lf 516127) (lf 516127)) (node (lf 1892581) (lf 1153022669072302092) (lf 1892581) (lf 1892581))) (node (node (lf 95118293049477) (lf 3375485) (lf 95118293049477) (lf 95118293049477)) (node (lf 8707709974640019669132) (lf 9297942731852075089960) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 57730333745161) (lf 2097403) (lf 57730333745161) (lf 57730333745161)) (node (lf 9224444023324234301610) (lf 7231862349700968775702) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004465157) (lf 8264952072126085890064) (lf 29139004465157) (lf 29139004465157)) (node (lf 134702322458773) (lf 138550008840236) (lf 134702322458773) (lf 134702322458773)) (node (lf 12396644407632368042000) (lf 1130538761970434152) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1135041812513980596) (lf 134154378182736) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10330573028832560988168) (lf 7379508360984463310872) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101717107974297) (lf 123157516910646) (lf 101717107974297) (lf 101717107974297)) (node (lf 778333) (lf 7969822176946659196936) (lf 778333) (lf 778333)) (node (lf 3416479) (lf 9003056034351061729318) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 80273610948740) (lf 3162391) (lf 9076770962947600744504) (lf 80273610948740)) (node (lf 221203) (lf 7896125281440327368728) (lf 221203) (lf 221203)) (node (lf 1548467) (lf 117661166649416) (lf 1548467) (lf 1548467)) (node (lf 6510321741) (lf 8560226073697495678984) (lf 6510321741) (lf 6510321741))) (node (node (lf 84122371432581) (lf 3293511) (lf 84122371432581) (lf 84122371432581)) (node (lf 10920940896786378440712) (lf 7084306415907579953182) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 11953940561512800755716) (lf 1130493676355878932) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 15638241477) (lf 7231862345302922264590) (lf 15638241477) (lf 15638241477))) (node (node (lf 87420906365063) (lf 83572547584016) (lf 87420906365063) (lf 87420906365063)) (node (lf 1433745) (lf 7527172394363048755240) (lf 1433745) (lf 1433745)) (node (lf 8560226109437932765320) (lf 1130511270958104632) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127590605) (lf 101166076067876) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 47830836387863) (lf 6420169582758764707864) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107957927) (lf 138550143057966) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106587207) (lf 1152999579059339272) (lf 48934106587207) (lf 48934106587207)) (node (lf 1112522164304265398) (lf 17181884534) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 10000375941) (lf 3522847) (lf 9002947964452679057476) (lf 10000375941)) (node (lf 10551960982613777399830) (lf 6715371533333206204444) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4362575917) (lf 137997836312584) (lf 4362575917) (lf 4362575917)) (node (lf 6510338079) (lf 78074720927756) (lf 6510338079) (lf 6510338079))) (node (node (lf 1006739467) (lf 3473761) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 98966650126366) (lf 128105521160357) (lf 128105521160357)) (node (lf 127008023060679) (lf 1130517865746268182) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986798663) (lf 114359142055956) (lf 7986798663) (lf 7986798663))) (node (node (lf 1224988445433233416) (lf 86871082516496) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12148170899) (lf 95669054717996) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947084) (lf 1130537660042870852) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1958097) (lf 135251071254566) (lf 1958097) (lf 1958097))) (node (node (lf 118207768879239) (lf 7895918115857467949080) (lf 118207768879239) (lf 118207768879239)) (node (lf 9076653869361651925142) (lf 109963242962996) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 118211661586583) (lf 101164197019656) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056427) (lf 9002839860469435924516) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4764917767) (lf 3506477) (lf 9076734941847163109446) (lf 4764917767)) (node (lf 1026919682631073957) (lf 95667980976156) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 16980091053) (lf 1130522262853320712) (lf 16980091053) (lf 16980091053)) (node (lf 123709890961617) (lf 7231862344203410636812) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 81000834017446539126980612) (lf 3244397) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59927477723173) (lf 123155906297886) (lf 59927477723173) (lf 59927477723173)) (node (lf 57730333745223) (lf 16846094424) (lf 57730333745223) (lf 57730333745223)) (node (lf 13282128667113555558440) (lf 8707908119275567382548) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1543675923) (lf 8264916043329066860560) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 8707800064226900869260) (lf 1130537660848177232) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 129755526299716) (lf 16577896691) (lf 16577896691))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953542169) (lf 7896071254737473241142) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 1153011673687425032) (lf 6510288921) (lf 6510288921)) (node (lf 17249050817) (lf 8707908128071660404772) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852209159) (lf 3408193) (lf 8707908156658962727000) (lf 40133852209159)) (node (lf 1035927981531660455) (lf 9298023790048298139676) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 12819292319) (lf 1130531059214909452) (lf 12819292319) (lf 12819292319)) (node (lf 1990887) (lf 8707908114877520871436) (lf 1990887) (lf 1990887))) (node (node (lf 6346382602072256233604) (lf 3473789) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 98967321215016) (lf 61026049777679) (lf 61026049777679)) (node (lf 110514274869385) (lf 1130512369127571492) (lf 110514274869385) (lf 110514274869385)) (node (lf 68726792429645) (lf 9076536757075279380502) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 99516071190675) (lf 7527136352371890192400) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 9298122878036193493036) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101206733) (lf 140754334613612) (lf 15101206733) (lf 15101206733)) (node (lf 2023543) (lf 129756868477016) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 7084369463003828371480) (lf 119307280507029) (lf 119307280507029)) (node (lf 106115288703129) (lf 138550679928886) (lf 106115288703129) (lf 106115288703129)) (node (lf 778267) (lf 1153022668803866632) (lf 778267) (lf 778267)) (node (lf 3178761) (lf 7969876246530466807864) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 90117) (lf 3195149) (lf 7674737348549831868472) (lf 90117)) (node (lf 119307280490633) (lf 9297978751853001097240) (lf 119307280490633) (lf 119307280490633)) (node (lf 833265998702641304) (lf 112163071557696) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 2056413) (lf 8707745983091911983112) (lf 2056413) (lf 2056413))) (node (node (lf 79790579942186610048679940) (lf 3547567) (lf 9076897081329353392216) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 7896125283639350624284) (lf 31338833174565) (lf 31338833174565)) (node (lf 1441187619047702584) (lf 10403037198) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7852597349) (lf 101164599672846) (lf 7852597349) (lf 7852597349))) (node (node (lf 7527046286980976582788) (lf 3408255) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11745419407) (lf 7379517376979811090472) (lf 11745419407) (lf 11745419407)) (node (lf 119310502125705) (lf 1130504672680280102) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980484331) (lf 8560181045397803286550) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516339626117) (lf 109960827043856) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638441930791) (lf 7896026214343152943150) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027399313) (lf 140754334695542) (lf 14027399313) (lf 14027399313)) (node (lf 7986667575) (lf 129757942218856) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 9076897063737167347768) (lf 4630585349)) (node (lf 1286173) (lf 138548666662936) (lf 1286173) (lf 1286173)) (node (lf 1564843) (lf 117661435084876) (lf 1564843) (lf 1564843)) (node (lf 8389369885) (lf 8560262102494514708488) (lf 8389369885) (lf 8389369885))) (node (node (lf 92919001391241) (lf 3211601) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 6641602572536254922782) (lf 128104447402149) (lf 128104447402149)) (node (lf 125358017413317) (lf 1130531059751780372) (lf 125358017413317) (lf 125358017413317)) (node (lf 16443547845) (lf 9076536752677232869390) (lf 16443547845) (lf 16443547845))) (node (node (lf 6420178585566483398790) (lf 6198808649475800924176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1417361) (lf 112161460944936) (lf 1417361) (lf 1417361)) (node (lf 1486246156249423882) (lf 1130533261190987832) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 7449960495) (lf 127554355527716) (lf 7449960495) (lf 7449960495))) (node (node (lf 84023517438318590189256710) (lf 7895909108658213191704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505339063) (lf 100067638165556) (lf 135802505339063) (lf 135802505339063)) (node (lf 103367511432038939215151174) (lf 7969660047360073564168) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986815033) (lf 8560036937906308562980) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 13221798021) (lf 3309861) (lf 9076770969544670511172) (lf 13221798021)) (node (lf 999903581552459926) (lf 7895963154052764991516) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 8389107765) (lf 1130485978969063432) (lf 8389107765) (lf 8389107765)) (node (lf 15101321375) (lf 107761535320076) (lf 15101321375) (lf 15101321375))) (node (node (lf 13624270987) (lf 3195235) (lf 13624270987) (lf 13624270987)) (node (lf 128105521160329) (lf 100066161770526) (lf 128105521160329) (lf 128105521160329)) (node (lf 126457260597382) (lf 1130538756467507222) (lf 126457260597382) (lf 126457260597382)) (node (lf 15638257831) (lf 135249863294996) (lf 15638257831) (lf 15638257831))) (node (node (lf 79724190736521) (lf 7379454313390888255504) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 7527082324569524437036) (lf 1482805) (lf 1482805)) (node (lf 130305886871693) (lf 1130531063107223622) (lf 130305886871693) (lf 130305886871693)) (node (lf 2105581) (lf 118759604551736) (lf 2105581) (lf 2105581))) (node (node (lf 100615985488007) (lf 7084306412609045069848) (lf 100615985488007) (lf 100615985488007)) (node (lf 35737953558581) (lf 7896125296833490157620) (lf 35737953558581) (lf 35737953558581)) (node (lf 8191327264458147414166) (lf 127552476479496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719037) (lf 8560172045895129923620) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 13355786375) (lf 3391797) (lf 1153040265150922822) (lf 13355786375)) (node (lf 30239724216359) (lf 7527082315773431414812) (lf 30239724216359) (lf 30239724216359)) (node (lf 4362592287) (lf 1130537656016338952) (lf 4362592287) (lf 4362592287)) (node (lf 1013431976714764496) (lf 8781388846397831544844) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 112710479093899) (lf 3482023) (lf 112710479093899) (lf 112710479093899)) (node (lf 11611234445) (lf 6715389554328785485864) (lf 11611234445) (lf 11611234445)) (node (lf 44535120437257) (lf 16846274670) (lf 44535120437257) (lf 44535120437257)) (node (lf 1049465172316979368) (lf 118757322850326) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14161191059) (lf 95667175669776) (lf 14161191059) (lf 14161191059)) (node (lf 134702859493557) (lf 8265042159511796252716) (lf 134702859493557) (lf 134702859493557)) (node (lf 53331750395977) (lf 1130534362850115672) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846103) (lf 7527055291976643887128) (lf 48932092846103) (lf 48932092846103)) (node (lf 35737953443865) (lf 7896107283534492270646) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709622395033) (lf 8560036922513145774088) (lf 123709622395033) (lf 123709622395033)) (node (lf 3187075) (lf 9076689888258703278118) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1161938600137375748) (lf 3440913) (lf 7969930289725995352120) (lf 1161938600137375748)) (node (lf 972861642219094152) (lf 7896071238244798824472) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 499763) (lf 123158187999296) (lf 499763) (lf 499763)) (node (lf 2056415) (lf 7969885227341442498568) (lf 2056415) (lf 2056415))) (node (node (lf 79791760605869320014209030) (lf 3260741) (lf 1153051262549065832) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 138548935098396) (lf 57728185999399) (lf 57728185999399)) (node (lf 175926223011896) (lf 1130512367651176462) (lf 175926223011896) (lf 175926223011896)) (node (lf 7315693637) (lf 118756785979406) (lf 7315693637) (lf 7315693637))) (node (node (lf 25840603750411) (lf 3539327) (lf 25840603750411) (lf 25840603750411)) (node (lf 11745468585) (lf 8264961092519480180776) (lf 11745468585) (lf 11745468585)) (node (lf 114912455598217) (lf 1130522264866586662) (lf 114912455598217) (lf 114912455598217)) (node (lf 139104127639725) (lf 9076734915458884042774) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 810733704834072708) (lf 1179664) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 65424633258007) (lf 109962840309806) (lf 65424633258007) (lf 65424633258007)) (node (lf 7718232147) (lf 8559919828922833928200) (lf 7718232147) (lf 7718232147)) (node (lf 135805995245751) (lf 134156257230956) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 2483200005) (lf 3490077) (lf 7969885260326791331908) (lf 2483200005)) (node (lf 846763051944411276) (lf 9298122867041077215256) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1466523) (lf 9298122895628379537484) (lf 1466523) (lf 1466523)) (node (lf 16980353229) (lf 8707908112678497615880) (lf 16980353229) (lf 16980353229))) (node (node (lf 6198790635083801870468) (lf 3490135) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335497) (lf 94568603549726) (lf 101716168335497) (lf 101716168335497)) (node (lf 125358017388676) (lf 140754333892628) (lf 125358017388676) (lf 125358017388676)) (node (lf 1892455) (lf 82473304375316) (lf 1892455) (lf 1892455))) (node (node (lf 783713206245908614) (lf 85771570872336) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1581201) (lf 123156577386536) (lf 1581201) (lf 1581201)) (node (lf 1679437) (lf 140754334187576) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 135250937036836) (lf 16040911023) (lf 16040911023))) (node (node (lf 87421443301523) (lf 6420178589958019465240) (lf 87421443301523) (lf 87421443301523)) (node (lf 100617327796375) (lf 7379562419573154644020) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748119) (lf 6789077433839769534472) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852466233) (lf 1153012775078117412) (lf 7852466233) (lf 7852466233)))) (node (node (node (lf 1543577607) (lf 3260711) (lf 1153049061109858372) (lf 1543577607)) (node (lf 29140078370853) (lf 94568469331996) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953559221) (lf 1130494775062216712) (lf 12953559221) (lf 12953559221)) (node (lf 12986944728738600517712) (lf 127552744914956) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 42333143932939) (lf 3342691) (lf 42333143932939) (lf 42333143932939)) (node (lf 11611234443) (lf 9298023791147809767454) (lf 11611234443) (lf 11611234443)) (node (lf 44535120453701) (lf 16845832248) (lf 44535120453701) (lf 44535120453701)) (node (lf 16577781959) (lf 8560027921910960783380) (lf 16577781959) (lf 16577781959))) (node (node (lf 14026940559) (lf 8264898028930557345808) (lf 14026940559) (lf 14026940559)) (node (lf 64325255864341) (lf 9297969755648862617644) (lf 64325255864341) (lf 64325255864341)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908945) (lf 134152767569976) (lf 1908945) (lf 1908945))) (node (node (lf 6715326495144419672198) (lf 8264898033328603856920) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558569) (lf 138550545711156) (lf 35737953558569) (lf 35737953558569)) (node (lf 9076798001593970114710) (lf 17180983304) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513899808129212) (lf 9076689887159191650340) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208417415) (lf 3424567) (lf 8560262142076933308496) (lf 11208417415)) (node (lf 10847144912193109417990) (lf 100066027552796) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 516151) (lf 10403020812) (lf 516151) (lf 516151)) (node (lf 1153045214430691536) (lf 8560117989505461846028) (lf 1153045214430691536) (lf 1153045214430691536))) (node (node (lf 95118293082253) (lf 3539321) (lf 95118293082253) (lf 95118293082253)) (node (lf 12684992653) (lf 94569274638376) (lf 12684992653) (lf 12684992653)) (node (lf 57730333810761) (lf 16510050422) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906726059) (lf 17181098006) (lf 15906726059) (lf 15906726059))) (node (node (lf 15944596496403) (lf 7527082309176361648144) (lf 15944596496403) (lf 15944596496403)) (node (lf 103915996881045) (lf 9298077842039919706156) (lf 103915996881045) (lf 103915996881045)) (node (lf 1513262256791060552) (lf 1130533264412213352) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 118761215164496) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846089) (lf 9297942723055982067736) (lf 48932092846089) (lf 48932092846089)) (node (lf 94298575369917379513745432) (lf 7896125297933001785398) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 119311374549144) (lf 7231952413996934955016) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260675) (lf 8560262118987189125158) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1138823) (lf 3490067) (lf 1153035866164822072) (lf 1138823)) (node (lf 972878684850651272) (lf 9298059816646293913624) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 417835) (lf 112163608428616) (lf 417835) (lf 417835)) (node (lf 2056395) (lf 9076689871766028861448) (lf 2056395) (lf 2056395))) (node (node (lf 92919001325703) (lf 3211591) (lf 1153056760912593012) (lf 92919001325703)) (node (lf 57727112224777) (lf 6346436652957855711262) (lf 57727112224777) (lf 57727112224777)) (node (lf 1153027620231151800) (lf 1130537656418992142) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6778560549) (lf 17181032462) (lf 6778560549) (lf 6778560549))) (node (node (lf 9961448981879765196806) (lf 6346364587667236257808) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1433769) (lf 105564391079976) (lf 1433769) (lf 1433769)) (node (lf 119311039013001) (lf 1130537658029604902) (lf 119311039013001) (lf 119311039013001)) (node (lf 16980484301) (lf 8707908120375079010326) (lf 16980484301) (lf 16980484301))) (node (node (lf 30238247673875) (lf 138548129792016) (lf 30238247673875) (lf 30238247673875)) (node (lf 93696104730989123407855638) (lf 1425454) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16309182611) (lf 7305550239107557474312) (lf 16309182611) (lf 16309182611)) (node (lf 135805928128694) (lf 17181818990) (lf 135805928128694) (lf 135805928128694)))) (node (node (node (lf 10000343173) (lf 3440927) (lf 7969930296323065118788) (lf 10000343173)) (node (lf 8117414155484147122316) (lf 9297870667660967264284) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9224227824150015983770) (lf 138552827412566) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1826911) (lf 9003074032256896827400) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793767399558) (lf 3375457) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11342749833) (lf 95668115193886) (lf 11342749833) (lf 11342749833)) (node (lf 1468229558448218118) (lf 1130504671606538262) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 7986864231) (lf 90169885884436) (lf 7986864231) (lf 7986864231))) (node (node (lf 44531361898509) (lf 6641539514444890226704) (lf 44531361898509) (lf 44531361898509)) (node (lf 7717969971) (lf 6641611587432091074604) (lf 7717969971) (lf 7717969971)) (node (lf 59928820162573) (lf 1130531062973005892) (lf 59928820162573) (lf 59928820162573)) (node (lf 1958121) (lf 114360350015526) (lf 1958121) (lf 1958121))) (node (node (lf 100615985504407) (lf 7526983234382605828120) (lf 100615985504407) (lf 100615985504407)) (node (lf 135801968320663) (lf 8265006135112823734324) (lf 135801968320663) (lf 135801968320663)) (node (lf 119311441649815) (lf 8707538817509052563464) (lf 119311441649815) (lf 119311441649815)) (node (lf 1693417238545760312) (lf 8560118002699601379364) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 2617368583) (lf 3375405) (lf 8560226107782356140102) (lf 2617368583)) (node (lf 99517413531813) (lf 6641611578635998052380) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685058205) (lf 936833943771676680) (lf 12685058205) (lf 12685058205)) (node (lf 1585320401323098192) (lf 17181016076) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 42334217674757) (lf 3342697) (lf 42334217674757) (lf 42334217674757)) (node (lf 1053937981860438154) (lf 112160789856286) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933703852103) (lf 16845946950) (lf 48933703852103) (lf 48933703852103)) (node (lf 1908841) (lf 7969885233938512265236) (lf 1908841) (lf 1908841))) (node (node (lf 14026940553) (lf 7084324422609508073488) (lf 14026940553) (lf 14026940553)) (node (lf 93091568025198314593222676) (lf 100067101294636) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 130306960629901) (lf 1044949473161969744) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986913395) (lf 114362363281476) (lf 7986913395) (lf 7986913395))) (node (node (lf 7896026205551489900678) (lf 6715389545532692463640) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3825655849) (lf 7527136373262611120182) (lf 3825655849) (lf 3825655849)) (node (lf 5973401673) (lf 8560027915313891016712) (lf 5973401673) (lf 5973401673)) (node (lf 210014640521278) (lf 9002983975657512042532) (lf 210014640521278) (lf 210014640521278)))) (node (node (node (lf 13745036271623) (lf 3506491) (lf 8707908152260916215888) (lf 13745036271623)) (node (lf 100617059360903) (lf 7527136358968959959068) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953575607) (lf 1130512367516958732) (lf 12953575607) (lf 12953575607)) (node (lf 1925349) (lf 7674737324360576057356) (lf 1925349) (lf 1925349))) (node (node (lf 112710479093893) (lf 3391869) (lf 112710479093893) (lf 112710479093893)) (node (lf 1433647) (lf 6715425583125804515368) (lf 1433647) (lf 1433647)) (node (lf 114912455614661) (lf 1130494776941264932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 7305649325995941199894) (lf 1941613) (lf 1941613))) (node (node (lf 83417800140907063963435012) (lf 7084369458605781860368) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 6936804533563976614036) (lf 117659287601196) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709085556937) (lf 140754334580840) (lf 123709085556937) (lf 123709085556937)) (node (lf 138554908754100) (lf 135253889826896) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 10330573028832560971784) (lf 98966247473176) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 106115288719529) (lf 138550679928886) (lf 106115288719529) (lf 106115288719529)) (node (lf 761939) (lf 8560117987306438590472) (lf 761939) (lf 761939)) (node (lf 3449251) (lf 1153049059096592422) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1089541) (lf 3211543) (lf 8707908139066776682552) (lf 1089541)) (node (lf 1286299) (lf 9298077831044803428376) (lf 1286299) (lf 1286299)) (node (lf 1548459) (lf 123158724870216) (lf 1548459) (lf 1548459)) (node (lf 8389402717) (lf 8707800026287440527368) (lf 8389402717) (lf 8389402717))) (node (node (lf 110510650499205) (lf 3342663) (lf 110510650499205) (lf 110510650499205)) (node (lf 10920940896786378424328) (lf 7379454321087469649950) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1459221259681832964) (lf 1130494775867523092) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638241445) (lf 7305649321597894688782) (lf 15638241445) (lf 15638241445))) (node (node (lf 96216999387271) (lf 83572547584016) (lf 96216999387271) (lf 96216999387271)) (node (lf 12953428137) (lf 109962437656616) (lf 12953428137) (lf 12953428137)) (node (lf 8560262138234951729288) (lf 1130512370469748792) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127590573) (lf 107763145932836) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 47832447000599) (lf 7084252369413516525592) (lf 47832447000599) (lf 47832447000599)) (node (lf 101717107957911) (lf 117659421818926) (lf 101717107957911) (lf 101717107957911)) (node (lf 65426915254343) (lf 5534689829625983565832) (lf 65426915254343) (lf 65426915254343)) (node (lf 7986913385) (lf 6789149506826970382372) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074117765) (lf 3178789) (lf 9076734940747651481668) (lf 11074117765)) (node (lf 10551960982613777399822) (lf 7084306414808068325404) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575901) (lf 1130480481410842632) (lf 4362575901) (lf 4362575901)) (node (lf 778327) (lf 6051198665889813790732) (lf 778327) (lf 778327))) (node (node (lf 9597722763) (lf 3490145) (lf 9597722763) (lf 9597722763)) (node (lf 128104447385737) (lf 98966650126366) (lf 128104447385737) (lf 128104447385737)) (node (lf 118210990497927) (lf 1130522263792844822) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798631) (lf 118757188632596) (lf 7986798631) (lf 7986798631))) (node (node (lf 10035389073414974177288) (lf 86871082516496) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388627) (lf 7895990184446622285868) (lf 12282388627) (lf 12282388627)) (node (lf 114912724082885) (lf 1130538759554515012) (lf 114912724082885) (lf 114912724082885)) (node (lf 17248919785) (lf 17181229094) (lf 17248919785) (lf 17248919785))) (node (node (lf 118209782161559) (lf 9297870665461944008728) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076626847213796245654) (lf 8265042163909842763828) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653068487) (lf 107761266884616) (lf 135804653068487) (lf 135804653068487)) (node (lf 2072701) (lf 9076626836764408348708) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 1153035867104346182) (lf 4765048839)) (node (lf 1026915284316102788) (lf 95667980976156) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 16980091037) (lf 1044920334828765192) (lf 16980091037) (lf 16980091037)) (node (lf 141302345474265) (lf 7305649320498383061004) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 86321394720907) (lf 3309933) (lf 86321394720907) (lf 86321394720907)) (node (lf 59926403915789) (lf 138549069316126) (lf 59926403915789) (lf 59926403915789)) (node (lf 48933166964745) (lf 15570526312) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257865) (lf 90170020102166) (lf 15638257865) (lf 15638257865))) (node (node (lf 3422740499) (lf 9297933711458680799248) (lf 3422740499) (lf 3422740499)) (node (lf 134702322573477) (lf 8265006130714777223212) (lf 134702322573477) (lf 134702322573477)) (node (lf 8707854109071898132620) (lf 1130538760359821392) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16443662547) (lf 135253084520516) (lf 16443662547) (lf 16443662547))) (node (node (lf 31337759301653) (lf 7895981166252251250712) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362543157) (lf 8265006136212335362102) (lf 4362543157) (lf 4362543157)) (node (lf 5973286937) (lf 6789149491433807593480) (lf 5973286937) (lf 5973286937)) (node (lf 141304224555201) (lf 9003056033251550101540) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 22541666230281) (lf 3440961) (lf 9003056061838852423768) (lf 22541666230281)) (node (lf 1035923583082487942) (lf 109961632350236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12819226783) (lf 1130533258238197772) (lf 12819226783) (lf 12819226783)) (node (lf 1990891) (lf 6051198666989325418510) (lf 1990891) (lf 1990891))) (node (node (lf 7526974222789667537028) (lf 3506557) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11142112669538808283150) (lf 98967321215016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 119311039013063) (lf 1130533259848810532) (lf 119311039013063) (lf 119311039013063)) (node (lf 68726792429613) (lf 7305658333195195957270) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857884217955877012) (lf 7527082325669036064814) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709085556881) (lf 1130537662861443182) (lf 123709085556881) (lf 123709085556881)) (node (lf 974963) (lf 130856380121176) (lf 974963) (lf 974963))) (node (node (lf 101715094462601) (lf 7527091320773662916632) (lf 101715094462601) (lf 101715094462601)) (node (lf 101716973658265) (lf 8265105215404137693238) (lf 101716973658265) (lf 101716973658265)) (node (lf 12765570287955020955674) (lf 7305793433487435923464) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3211529) (lf 8560172056890246201400) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 8560181064089500958776) (lf 155653)) (node (lf 119309428007061) (lf 7527136356769936703512) (lf 119309428007061) (lf 119309428007061)) (node (lf 864792845495894168) (lf 9298077853035035983936) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1810587) (lf 9002893888271801679880) (lf 1810587) (lf 1810587))) (node (node (lf 79791760533807327459983364) (lf 3178821) (lf 1153055659521900632) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 9298077833243826683932) (lf 22542605918217) (lf 22542605918217)) (node (lf 1441187619047702584) (lf 16845488142) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7047258181) (lf 107761669537806) (lf 7047258181) (lf 7047258181))) (node (node (lf 1171471) (lf 3441023) (lf 1171471) (lf 1171471)) (node (lf 16040452263) (lf 7527091329569755938856) (lf 16040452263) (lf 16040452263)) (node (lf 128106595147913) (lf 1130511269750145062) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906726093) (lf 7969930271034297679894) (lf 15906726093) (lf 15906726093))) (node (node (lf 702645114753925252) (lf 112159850332176) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 31339772698647) (lf 7527136368864564609070) (lf 31339772698647) (lf 31339772698647)) (node (lf 15101206673) (lf 76974940848136) (lf 15101206673) (lf 15101206673)) (node (lf 7986896983) (lf 134155988795496) (lf 7986896983) (lf 7986896983)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 1153055657374416952) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 117657945423896) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564827) (lf 138552156323916) (lf 1564827) (lf 1564827)) (node (lf 15101305037) (lf 8707836055084459556872) (lf 15101305037) (lf 15101305037))) (node (node (lf 110511187435657) (lf 3244369) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416524455) (lf 6715389548831227346974) (lf 12416524455) (lf 12416524455)) (node (lf 112163609419908) (lf 1130533258775068692) (lf 112163609419908) (lf 112163609419908)) (node (lf 16443547813) (lf 8707836058382994440206) (lf 16443547813) (lf 16443547813))) (node (node (lf 711647915559436422) (lf 6420169578360718196752) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12953395345) (lf 112161460944936) (lf 12953395345) (lf 12953395345)) (node (lf 15772262603) (lf 1130534360702631992) (lf 15772262603) (lf 15772262603)) (node (lf 7449927727) (lf 129753378816036) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546408279848181778) (lf 9297861658262689251352) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101717107859607) (lf 100067638165556) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511432038939215151126) (lf 8707529810309797806088) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986683961) (lf 8707610890496253411364) (lf 7986683961) (lf 7986683961)))) (node (node (node (lf 7231862348606289805445) (lf 3162407) (lf 1153040265016705092) (lf 7231862348606289805445)) (node (lf 999903581552459918) (lf 9297915703657241051164) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4094009373) (lf 10402988040) (lf 4094009373) (lf 4094009373)) (node (lf 14967038111) (lf 108861046964236) (lf 14967038111) (lf 14967038111))) (node (node (lf 7453250302387237781643) (lf 3228003) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8560118005452542083208) (lf 7527136360068471586846) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1035945575462789254) (lf 11007123492) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16577847527) (lf 17181081620) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731956877) (lf 7527028265980833103888) (lf 9731956877) (lf 9731956877)) (node (lf 29140480991253) (lf 98967589650476) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510062301381) (lf 1130533262130511942) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941713) (lf 127555697705016) (lf 1941713) (lf 1941713))) (node (node (lf 118208171532423) (lf 7379454317788934766616) (lf 118208171532423) (lf 118208171532423)) (node (lf 31339772813353) (lf 1474612) (lf 31339772813353) (lf 31339772813353)) (node (lf 9076798002144061571222) (lf 129751499767816) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 9445872513900345131228) (lf 9076680879959936892964) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 10134610055) (lf 3424565) (lf 9003056051943247773766) (lf 10134610055)) (node (lf 10847144912193109426215) (lf 98966515908636) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 532543) (lf 1130538755527983112) (lf 532543) (lf 532543)) (node (lf 1153045214564942040) (lf 1153011673955860492) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 86321394720901) (lf 3252619) (lf 86321394720901) (lf 86321394720901)) (node (lf 12684992677) (lf 7084324435803647606824) (lf 12684992677) (lf 12684992677)) (node (lf 57730333745221) (lf 16375832692) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449976939) (lf 127553416003606) (lf 7449976939) (lf 7449976939))) (node (node (lf 14161207443) (lf 9297942718657935556624) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 9298059827641410191404) (lf 101716973625493) (lf 101716973625493)) (node (lf 44535388905489) (lf 1130537661385048152) (lf 44535388905489) (lf 44535388905489)) (node (lf 8389566579) (lf 129755660517446) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362543145) (lf 8265042165009354391606) (lf 4362543145) (lf 4362543145)) (node (lf 123159866687688) (lf 8707610875103090622472) (lf 123159866687688) (lf 123159866687688)) (node (lf 3195139) (lf 8560226090190170095654) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3457297) (lf 8560226100085774745656) (lf 1106053)) (node (lf 972878684850667668) (lf 9298023787849274884120) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 499755) (lf 138551351017536) (lf 499755) (lf 499755)) (node (lf 1728715) (lf 8560181037701221892104) (lf 1728715) (lf 1728715))) (node (node (lf 79791760605869320014209028) (lf 3293509) (lf 9076897090125446414440) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 117658213859356) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575609) (lf 1130517865209397262) (lf 12953575609) (lf 12953575609)) (node (lf 7315693605) (lf 127552879132686) (lf 7315693605) (lf 7315693605))) (node (node (lf 25840603750407) (lf 5756068777307456864272) (lf 25840603750407) (lf 25840603750407)) (node (lf 12953444525) (lf 9297978760649094119464) (lf 12953444525) (lf 12953444525)) (node (lf 128107668906181) (lf 1130531060959739942) (lf 128107668906181) (lf 128107668906181)) (node (lf 16980484325) (lf 8560262110191096102934) (lf 16980484325) (lf 16980484325))) (node (node (lf 810733705035423876) (lf 117657408552976) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 65425170161703) (lf 112161863598126) (lf 65425170161703) (lf 65425170161703)) (node (lf 1522279351986053138) (lf 8707493781512778776584) (lf 1522279351986053138) (lf 1522279351986053138)) (node (lf 135805189939383) (lf 135255768875116) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 4630683653) (lf 3522845) (lf 8560181070686570725444) (lf 4630683653)) (node (lf 990878240020267148) (lf 6346391615862070296604) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 2056371) (lf 1753174) (lf 2056371) (lf 2056371)) (node (lf 14832738461) (lf 9003056017858387312648) (lf 14832738461) (lf 14832738461))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160359) (lf 9297933719155262193694) (lf 128105521160359) (lf 128105521160359)) (node (lf 1630279) (lf 10403102742) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 6789077440436839301140) (lf 7449944167) (lf 7449944167))) (node (node (lf 783713206178758790) (lf 85771570872336) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 864786797510852752) (lf 138549740404776) (lf 864786797510852752) (lf 864786797510852752)) (node (lf 59928820162635) (lf 1130512371275055172) (lf 59928820162635) (lf 59928820162635)) (node (lf 131407344877742) (lf 17181212708) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 100615582834835) (lf 6641539518842936737816) (lf 100615582834835) (lf 100615582834835)) (node (lf 135801968418983) (lf 7527136372163099492404) (lf 135801968418983) (lf 135801968418983)) (node (lf 122610110881991) (lf 7305586267904576503816) (lf 122610110881991) (lf 122610110881991)) (node (lf 7047159865) (lf 7231952429390097743908) (lf 7047159865) (lf 7047159865)))) (node (node (node (lf 2617319431) (lf 3309863) (lf 1153051260133146692) (lf 2617319431)) (node (lf 10773348923201055662084) (lf 94568469331996) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953559197) (lf 1130504670667014152) (lf 12953559197) (lf 12953559197)) (node (lf 1585320401457348696) (lf 129751768203276) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 24740957921293) (lf 3178857) (lf 24740957921293) (lf 24740957921293)) (node (lf 15772000427) (lf 109961766567966) (lf 15772000427) (lf 15772000427)) (node (lf 48933166964805) (lf 13154607172) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577781927) (lf 7674674278363839266836) (lf 16577781927) (lf 16577781927))) (node (node (lf 9731940489) (lf 9297915697060171284496) (lf 9731940489) (lf 9731940489)) (node (lf 64324987297813) (lf 7084369473998944649260) (lf 64324987297813) (lf 64324987297813)) (node (lf 130306960629957) (lf 140754334302278) (lf 130306960629957) (lf 130306960629957)) (node (lf 2105553) (lf 135252279214136) (lf 2105553) (lf 2105553))) (node (node (lf 7895918115861830975622) (lf 9297915701458217795608) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737953558553) (lf 123157382692916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1777753) (lf 6125057697579801018376) (lf 1777753) (lf 1777753)) (node (lf 9335178535360133824700) (lf 8560262117887677497380) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355901063) (lf 3277113) (lf 8707836094666878156880) (lf 13355901063)) (node (lf 100617059377319) (lf 100066027552796) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228243487) (lf 16845471756) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 8707691942095406694412) (lf 843877) (lf 843877))) (node (node (lf 112710479126669) (lf 3187075) (lf 112710479126669) (lf 112710479126669)) (node (lf 15906218125) (lf 9297933724652820332584) (lf 15906218125) (lf 15906218125)) (node (lf 48933703852041) (lf 16846340214) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943819) (lf 6125057705276382412822) (lf 16040943819) (lf 16040943819))) (node (node (lf 29139004465171) (lf 98965710602256) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702859460773) (lf 1409068) (lf 134702859460773) (lf 134702859460773)) (node (lf 1513254010118275088) (lf 1130534363923857512) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104664461493) (lf 127557308317776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10330573011789929414664) (lf 6715425574329711493144) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115288719541) (lf 1490998) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905540248) (lf 7305739390291907379208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3293443) (lf 8707836071577133973542) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 8560262128882793775160) (lf 1204359)) (node (lf 237595) (lf 112160387203096) (lf 237595) (lf 237595)) (node (lf 11584834534455200006170) (lf 112163608428616) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 9224371956932425629850) (lf 1153030365385375752) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 110511187370119) (lf 3227975) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728185999369) (lf 6641584558137745408030) (lf 57728185999369) (lf 57728185999369)) (node (lf 1613893) (lf 10403086356) (lf 1613893) (lf 1613893)) (node (lf 15906709733) (lf 6125057700878335901710) (lf 15906709733) (lf 15906709733))) (node (node (lf 87420906365067) (lf 6641512492847125954576) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953444497) (lf 7896071247040891846696) (lf 12953444497) (lf 12953444497)) (node (lf 8560262142083443769540) (lf 1130538757541249062) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484269) (lf 9076843001849941131286) (lf 16980484269) (lf 16980484269))) (node (node (lf 17044108140551) (lf 5829873772398985314328) (lf 17044108140551) (lf 17044108140551)) (node (lf 93696104703966975552176150) (lf 117659421818926) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 133055269986450) (lf 7969633025762309292040) (lf 133055269986450) (lf 133055269986450)) (node (lf 1112522164304265398) (lf 135256305746036) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3473695) (lf 8560226106682844512324) (lf 11074084997)) (node (lf 1302559) (lf 6346436651858344083484) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 138552827412566) (lf 1548349) (lf 1548349)) (node (lf 6510338135) (lf 1153051256106614792) (lf 6510338135) (lf 6510338135))) (node (node (lf 7379454317793767399556) (lf 3408225) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637749925) (lf 95668115193886) (lf 15637749925) (lf 15637749925)) (node (lf 12027736550504451858438) (lf 1130511268676403222) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 7449927751) (lf 101165002326036) (lf 7449927751) (lf 7449927751))) (node (node (lf 44531361898505) (lf 7084261372214724771856) (lf 44531361898505) (lf 44531361898505)) (node (lf 11289920813158069854226) (lf 6715398563727063498796) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 59929625468997) (lf 1130533261996294212) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248936145) (lf 118758396592166) (lf 17248936145) (lf 17248936145))) (node (node (lf 118208171548823) (lf 86871619387416) (lf 118208171548823) (lf 118208171548823)) (node (lf 7010591510958326464662) (lf 9298023803242437673012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 135804250415255) (lf 90169080578056) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072827) (lf 8707691955289546227748) (lf 2072827) (lf 2072827)))) (node (node (node (lf 4764852231) (lf 3391789) (lf 8707800060372300988486) (lf 4764852231)) (node (lf 99517145063557) (lf 6715398554930970476572) (lf 99517145063557) (lf 99517145063557)) (node (lf 16980091061) (lf 1130517864806744072) (lf 16980091061) (lf 16980091061)) (node (lf 123710025179345) (lf 6125057699778824273932) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 42334217805837) (lf 3178861) (lf 42334217805837) (lf 42334217805837)) (node (lf 1417261) (lf 112160789856286) (lf 1417261) (lf 1417261)) (node (lf 57729796874311) (lf 13959913552) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274537) (lf 8707800032884510294036) (lf 7047274537) (lf 7047274537))) (node (node (lf 936828446616682632) (lf 94567664025616) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740197) (lf 7896026213243641315372) (lf 101716973740197) (lf 101716973740197)) (node (lf 8707854109071898132676) (lf 1130531063778312272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852679251) (lf 118760409858116) (lf 7852679251) (lf 7852679251))) (node (node (lf 7896026205551422750854) (lf 7084324427007554584600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3825655833) (lf 105565330604086) (lf 3825655833) (lf 3825655833)) (node (lf 5973401625) (lf 8707601867903835865096) (lf 5973401625) (lf 5973401625)) (node (lf 210014103650366) (lf 9076770951952484466724) (lf 210014103650366) (lf 210014103650366)))) (node (node (node (lf 22541129293831) (lf 3350935) (lf 9076843033735778336848) (lf 22541129293831)) (node (lf 127005875364007) (lf 105563585773596) (lf 127005875364007) (lf 127005875364007)) (node (lf 12953575583) (lf 972862741059141644) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 8560226075896518934540) (lf 1990885) (lf 1990885))) (node (node (lf 112711552835717) (lf 3416479) (lf 112711552835717) (lf 112711552835717)) (node (lf 61026049810471) (lf 7084360464600666636328) (lf 61026049810471) (lf 61026049810471)) (node (lf 119310502125765) (lf 1130504672546062372) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792478797) (lf 7969732112650693017622) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10182836929063844724740) (lf 100065222246416) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 123156845821996) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14027432137) (lf 1130534364192292972) (lf 14027432137) (lf 14027432137)) (node (lf 134706416615604) (lf 17181573200) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 84122774184073) (lf 98966247473176) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115288719513) (lf 117659958689846) (lf 106115288719513) (lf 106115288719513)) (node (lf 761883) (lf 8707691939896383438856) (lf 761883) (lf 761883)) (node (lf 3514795) (lf 7305793459875714990136) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 872488965) (lf 3277079) (lf 9003056044246666379320) (lf 872488965)) (node (lf 1302683) (lf 1245208) (lf 1302683) (lf 1302683)) (node (lf 1548443) (lf 138551887888456) (lf 1548443) (lf 1548443)) (node (lf 6510321693) (lf 9002947931467330224136) (lf 6510321693) (lf 6510321693))) (node (node (lf 92919001325701) (lf 3244363) (lf 92919001325701) (lf 92919001325701)) (node (lf 11342766245) (lf 92369580261406) (lf 11342766245) (lf 11342766245)) (node (lf 1459221259950268420) (lf 1130504671472320532) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 16443613413) (lf 7969732108252646506510) (lf 16443613413) (lf 16443613413))) (node (node (lf 96217938927759) (lf 7895891089861657165840) (lf 96217938927759) (lf 96217938927759)) (node (lf 11611218065) (lf 109962437656616) (lf 11611218065) (lf 11611218065)) (node (lf 8560262142083443769480) (lf 1130517868027969592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104127393965) (lf 108862657576996) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 30238650327059) (lf 7526974227183351070744) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802102669491) (lf 123156980039726) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106488855) (lf 81372987424776) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913369) (lf 7231871364596804927524) (lf 7986913369) (lf 7986913369)))) (node (node (node (lf 13221601413) (lf 3195173) (lf 1153035866970128452) (lf 13221601413)) (node (lf 86441664369572064459407374) (lf 7527028272577902870556) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389140541) (lf 698136016694919176) (lf 8389140541) (lf 8389140541)) (node (lf 6376054815) (lf 7674521151578461880332) (lf 6376054815) (lf 6376054815))) (node (node (lf 11476770955) (lf 3514795) (lf 11476770955) (lf 11476770955)) (node (lf 12416524425) (lf 9297969747952281223198) (lf 12416524425) (lf 12416524425)) (node (lf 127007083520135) (lf 1130531059885998102) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 127553281785876) (lf 6912794663) (lf 6912794663))) (node (node (lf 1225023080250851340) (lf 9297870661063897497616) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16308953267) (lf 9297942734051098345516) (lf 16308953267) (lf 16308953267)) (node (lf 114912724082829) (lf 140754334285892) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906709713) (lf 107764488110136) (lf 15906709713) (lf 15906709713))) (node (node (lf 100615985488019) (lf 6346436649659320827928) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 9298059832039456702516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122609976533143) (lf 108860778528776) (lf 122609976533143) (lf 122609976533143)) (node (lf 1711436585662906428) (lf 1153022670682914852) (lf 1711436585662906428) (lf 1711436585662906428)))) (node (node (node (lf 9597689991) (lf 3408175) (lf 8560262136579375169606) (lf 9597689991)) (node (lf 1026919682362613892) (lf 9297942725255005323292) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1564735) (lf 1130531058946473992) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 7969732107153134878732) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 95117487743115) (lf 3162479) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316684945203691532) (lf 117658348077086) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 57729259986953) (lf 16846225512) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257833) (lf 91269531746326) (lf 15638257833) (lf 15638257833))) (node (node (lf 82814444134824463330082835) (lf 7084333429808762830864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322573461) (lf 9298023798844391161900) (lf 134702322573461) (lf 134702322573461)) (node (lf 8707854107422429315212) (lf 1044953871208480856) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 17181474884) (lf 16443662515) (lf 16443662515))) (node (node (lf 48929945346069) (lf 9297933715856727310360) (lf 48929945346069) (lf 48929945346069)) (node (lf 31339638497305) (lf 9298023804341949300790) (lf 31339638497305) (lf 31339638497305)) (node (lf 123709622509769) (lf 7305658325498614562824) (lf 123709622509769) (lf 123709622509769)) (node (lf 17248821441) (lf 9076843009546522525732) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 40133852274697) (lf 3473729) (lf 9076843038133824847960) (lf 40133852274697)) (node (lf 1035927981128999046) (lf 109961632350236) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 864796144030826654) (lf 1130537656284774412) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 133056612319460) (lf 82472901722126) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 7527046280383705464964) (lf 3539325) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11142328850567594852366) (lf 7896017203845363302440) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 128107132035271) (lf 1130534359360454692) (lf 128107132035271) (lf 128107132035271)) (node (lf 68726792233005) (lf 7674674279463350894614) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 86321931657349) (lf 105562780467216) (lf 86321931657349) (lf 86321931657349)) (node (lf 9002857885867424645268) (lf 98967723868206) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14027432081) (lf 1130538762373087342) (lf 14027432081) (lf 14027432081)) (node (lf 974951) (lf 134154915053656) (lf 974951) (lf 974951))) (node (node (lf 119307280507017) (lf 100065759117336) (lf 119307280507017) (lf 119307280507017)) (node (lf 7084382990303170461848) (lf 109964048269376) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 1827037) (lf 7674728314962298044424) (lf 1827037) (lf 1827037)) (node (lf 3260681) (lf 8707746009480191049784) (lf 3260681) (lf 3260681)))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 9076689898154307928120) (lf 155655)) (node (lf 119309428007049) (lf 105563317338136) (lf 119309428007049) (lf 119309428007049)) (node (lf 864792845361676440) (lf 1572928) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827027) (lf 1153029265873731592) (lf 1827027) (lf 1827027))) (node (node (lf 79791760605864921497911300) (lf 3195205) (lf 1153056759033544792) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1277980) (lf 57727112241189) (lf 57727112241189)) (node (lf 175926223028284) (lf 1130494775464869902) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047258149) (lf 108861181181966) (lf 7047258149) (lf 7047258149))) (node (node (lf 25839664226315) (lf 3473791) (lf 25839664226315) (lf 25839664226315)) (node (lf 16040452239) (lf 100066832859176) (lf 16040452239) (lf 16040452239)) (node (lf 119311039013061) (lf 1130512369261789222) (lf 119311039013061) (lf 119311039013061)) (node (lf 15906726061) (lf 8707800033984021921814) (lf 15906726061) (lf 15906726061))) (node (node (lf 810733705035423890) (lf 112159850332176) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 65424767508519) (lf 105564793733166) (lf 65424767508519) (lf 65424767508519)) (node (lf 1008921229187940496) (lf 6789032397843495747592) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7986896951) (lf 135255500439656) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2483134469) (lf 3391773) (lf 1153056756886061112) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 138548666662936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 2056383) (lf 117661435084876) (lf 2056383) (lf 2056383)) (node (lf 16980386013) (lf 9076770936559321677832) (lf 16980386013) (lf 16980386013))) (node (node (lf 110512261177481) (lf 3277139) (lf 110512261177481) (lf 110512261177481)) (node (lf 11342766217) (lf 7084324430306089467934) (lf 11342766217) (lf 11342766217)) (node (lf 1026932878649892996) (lf 1130537656821645332) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15369543845) (lf 1153040261392826382) (lf 15369543845) (lf 15369543845))) (node (node (lf 783705509597364358) (lf 7379400270195359711248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1581225) (lf 1376296) (lf 1581225) (lf 1581225)) (node (lf 13758980235) (lf 1130537659237564472) (lf 13758980235) (lf 13758980235)) (node (lf 1648378493627318318) (lf 130852890460196) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 84023517546404981246148614) (lf 6198817661073102192664) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 135802102669479) (lf 8264961099116549947444) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311441748167) (lf 82472499068936) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597337) (lf 9002758795676143108132) (lf 7852597337) (lf 7852597337)))) (node (node (node (lf 1105927) (lf 3211559) (lf 8707908145663846449220) (lf 1105927)) (node (lf 8191210140077751713934) (lf 6420241642551826022428) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389107757) (lf 16845438984) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 114358605185036) (lf 1843297) (lf 1843297))) (node (node (lf 1155085) (lf 3260771) (lf 1155085) (lf 1155085)) (node (lf 3154485291) (lf 105563719991326) (lf 3154485291) (lf 3154485291)) (node (lf 126458200121478) (lf 16845668388) (lf 126458200121478) (lf 126458200121478)) (node (lf 16040911047) (lf 7231862348601457147924) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956873) (lf 92368640737296) (lf 9731956873) (lf 9731956873)) (node (lf 31339638464533) (lf 98967589650476) (lf 31339638464533) (lf 31339638464533)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (node (lf 17248886993) (lf 129754720993336) (lf 17248886993) (lf 17248886993))) (node (node (lf 118209782210711) (lf 92369177608216) (lf 118209782210711) (lf 118209782210711)) (node (lf 31339772813337) (lf 117659824472116) (lf 31339772813337) (lf 31339772813337)) (node (lf 9076770979996205891734) (lf 134149546344456) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345131196) (lf 7969885242734605287460) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 11208351879) (lf 3359031) (lf 9076843028238220197958) (lf 11208351879)) (node (lf 10847144907794660253702) (lf 9297969746852769595420) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 4228309039) (lf 140754333794312) (lf 4228309039) (lf 4228309039)) (node (lf 1153045214564942032) (lf 7231952416195958210572) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 95117487743109) (lf 3424633) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 7379472340983537303592) (lf 11611185293) (lf 11611185293)) (node (lf 48933166948361) (lf 16846323828) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449960491) (lf 129752439291926) (lf 7449960491) (lf 7449960491))) (node (node (lf 7748434236364146507923) (lf 7084360451406527102992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 53331750395921) (lf 1130538760896692312) (lf 53331750395921) (lf 53331750395921)) (node (lf 8389566565) (lf 135253218738246) (lf 8389566565) (lf 8389566565))) (node (node (lf 48929945329673) (lf 95667712540696) (lf 48929945329673) (lf 48929945329673)) (node (lf 4362543129) (lf 112162400469046) (lf 4362543129) (lf 4362543129)) (node (lf 1008925627905540248) (lf 9002758780282980319240) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3219847) (lf 8707800042780114944038) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3490065) (lf 8707800052675719594040) (lf 1138821)) (node (lf 7969822186296669536392) (lf 109961363914776) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 516147) (lf 117660629778496) (lf 516147) (lf 516147)) (node (lf 2056403) (lf 8707754990291166740488) (lf 2056403) (lf 2056403))) (node (node (lf 84122371432583) (lf 3342661) (lf 1153055660595642472) (lf 84122371432583)) (node (lf 31338833158153) (lf 138548935098396) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728441) (lf 1130531059349127182) (lf 141300197728441) (lf 141300197728441)) (node (lf 7852564549) (lf 129751902421006) (lf 7852564549) (lf 7852564549))) (node (node (lf 9961376916589078724614) (lf 5829855753602429288464) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1433773) (lf 7527136365566029725736) (lf 1433773) (lf 1433773)) (node (lf 119310502109321) (lf 1130533259983028262) (lf 119310502109321) (lf 119310502109321)) (node (lf 15906676941) (lf 8707836062781040951318) (lf 15906676941) (lf 15906676941))) (node (node (lf 1237015) (lf 138548129792016) (lf 1237015) (lf 1237015)) (node (lf 65424633159703) (lf 112161863598126) (lf 65424633159703) (lf 65424633159703)) (node (lf 16309215443) (lf 78074452492296) (lf 16309215443) (lf 16309215443)) (node (lf 135805928259798) (lf 17181802604) (lf 135805928259798) (lf 135805928259798)))) (node (node (node (lf 4630814725) (lf 3359007) (lf 9002902928456405270596) (lf 4630814725)) (node (lf 990895282651873428) (lf 86871887822876) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 2056363) (lf 1835104) (lf 2056363) (lf 2056363)) (node (lf 16980353181) (lf 9076842994153359736840) (lf 16980353181) (lf 16980353181))) (node (node (lf 7379454313395251101828) (lf 3391835) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402121) (lf 6715398556030482104350) (lf 128104447402121) (lf 128104447402121)) (node (lf 1468229559387750471) (lf 16845553686) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 7047274567) (lf 7674521155976508391444) (lf 7047274567) (lf 7047274567))) (node (node (lf 1187857) (lf 6198817656675055681552) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 123156577386536) (lf 1466419) (lf 1466419)) (node (lf 59928820162629) (lf 1130517868833275972) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960233) (lf 101166210285606) (lf 16040960233) (lf 16040960233))) (node (node (lf 118207768879251) (lf 6715326495137909162008) (lf 118207768879251) (lf 118207768879251)) (node (lf 105015642742935) (lf 105565196386356) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610110881943) (lf 7674521149379438624776) (lf 122610110881943) (lf 122610110881943)) (node (lf 1693418338862694456) (lf 7305739405685070168100) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 4764803079) (lf 3326247) (lf 1153056757691367492) (lf 4764803079)) (node (lf 10773348927599102173188) (lf 7895981168451274506268) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 16980123837) (lf 1130511267736879112) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 134149814779916) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 42333143965709) (lf 3211625) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452171) (lf 109961766567966) (lf 11745452171) (lf 11745452171)) (node (lf 57729259987013) (lf 16845930564) (lf 57729259987013) (lf 57729259987013)) (node (lf 15503777959) (lf 7969822183543728963604) (lf 15503777959) (lf 15503777959))) (node (node (lf 114908697043081) (lf 6420241635954756255760) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337380) (lf 7379517379178834346028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121509793800333) (lf 972891879123910736) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153052362330144976) (lf 17181376568) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 7896026205551489900690) (lf 6420241640352802766872) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4362543159) (lf 138550545711156) (lf 4362543159) (lf 4362543159)) (node (lf 6510288983) (lf 6789140484234552836104) (lf 6510288983) (lf 6510288983)) (node (lf 7986864191) (lf 8707836070477622345764) (lf 7986864191) (lf 7986864191)))) (node (node (node (lf 13356032135) (lf 3359035) (lf 9076770976141740277840) (lf 13356032135)) (node (lf 127005338443943) (lf 7896026204447548293148) (lf 127005338443943) (lf 127005338443943)) (node (lf 516143) (lf 1130494775330652172) (lf 516143) (lf 516143)) (node (lf 1594336947366314084) (lf 9076626823570268815372) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 112711552868493) (lf 3219847) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 95668786282536) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 2097307) (lf 57729796874249) (lf 57729796874249)) (node (lf 15772246187) (lf 6789140491931134230550) (lf 15772246187) (lf 15772246187))) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702859460757) (lf 117659287601196) (lf 134702859460757) (lf 134702859460757)) (node (lf 1513262256791027728) (lf 1130537662458789992) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 138554908754148) (lf 129756331606096) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10330573028832560988180) (lf 7084360455804573614104) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 101717107974313) (lf 117659958689846) (lf 101717107974313) (lf 101717107974313)) (node (lf 123159866572952) (lf 7674674271766769500168) (lf 123159866572952) (lf 123159866572952)) (node (lf 3326211) (lf 8707908129171172032550) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 9002983986652628320312) (lf 1204363)) (node (lf 253979) (lf 112160387203096) (lf 253979) (lf 253979)) (node (lf 1564861) (lf 1638472) (lf 1564861) (lf 1564861)) (node (lf 1810525) (lf 7969930263337716285448) (lf 1810525) (lf 1810525))) (node (node (lf 110512261111943) (lf 3260743) (lf 110512261111943) (lf 110512261111943)) (node (lf 10920940896786378440740) (lf 6715371534432717832222) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1459221259950293061) (lf 16845537300) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 16443580645) (lf 6789140487533087719438) (lf 16443580645) (lf 16443580645))) (node (node (lf 96216999387275) (lf 6715299469142098378768) (lf 96216999387275) (lf 96216999387275)) (node (lf 1581231) (lf 8265006128515753967656) (lf 1581231) (lf 1581231)) (node (lf 7969930299079227113608) (lf 140754334040102) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906480301) (lf 91270471270436) (lf 15906480301) (lf 15906480301))) (node (node (lf 30238650343447) (lf 6346382606463792283672) (lf 30238650343447) (lf 30238650343447)) (node (lf 93696104730989123407757334) (lf 123156980039726) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1761367) (lf 8559928836122088685576) (lf 1761367) (lf 1761367)) (node (lf 135805122822326) (lf 17181868148) (lf 135805122822326) (lf 135805122822326)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 8707800059272789360708) (lf 13221568645)) (node (lf 10551960965571011592206) (lf 6420223628153316507676) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362575925) (lf 138553498501216) (lf 4362575925) (lf 4362575925)) (node (lf 794719) (lf 9076897037348888281096) (lf 794719) (lf 794719))) (node (node (lf 1138699) (lf 3440993) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 9297942726354516951070) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468229559387742214) (lf 1130512368188047382) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 7449927719) (lf 108861583835156) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361882121) (lf 7526983229984559317008) (lf 44531361882121) (lf 44531361882121)) (node (lf 12282405043) (lf 7527055302971760164908) (lf 12282405043) (lf 12282405043)) (node (lf 59928551661581) (lf 1130534361507938372) (lf 59928551661581) (lf 59928551661581)) (node (lf 2105583) (lf 127554489745446) (lf 2105583) (lf 2105583))) (node (node (lf 100615582834823) (lf 86871619387416) (lf 100615582834823) (lf 100615582834823)) (node (lf 9076653869361651925158) (lf 109963242962996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 135804116164807) (lf 91268592222216) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056435) (lf 8781478931584518651940) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2617434119) (lf 3457325) (lf 9002947965552190685254) (lf 2617434119)) (node (lf 810742502202318980) (lf 7527055294175667142684) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 12684992669) (lf 972862740790706184) (lf 12684992669) (lf 12684992669)) (node (lf 141302345490649) (lf 6789140486433576091660) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 81000833945388945089052676) (lf 3195245) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926403964965) (lf 1294366) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453641) (lf 16846028880) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047028777) (lf 8707836061681529323540) (lf 7047028777) (lf 7047028777))) (node (node (lf 1204243) (lf 94567664025616) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 7527136367765052981292) (lf 101716973740181) (lf 101716973740181)) (node (lf 8117504253868195217548) (lf 1130534362313244752) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7986896947) (lf 127556503011396) (lf 7986896947) (lf 7986896947))) (node (node (lf 1253401) (lf 94568200896536) (lf 1253401) (lf 1253401)) (node (lf 35737953542185) (lf 105565330604086) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510288969) (lf 9002749773083725561864) (lf 6510288969) (lf 6510288969)) (node (lf 17249050849) (lf 1153040262869221412) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 40133315338247) (lf 3375425) (lf 1153049061915164752) (lf 40133315338247)) (node (lf 819750800968704134) (lf 105563585773596) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 12819292335) (lf 1130522263121756172) (lf 12819292335) (lf 12819292335)) (node (lf 1925351) (lf 8707836057283482812428) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3441021) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049810447) (lf 7379508369780556333096) (lf 61026049810447) (lf 61026049810447)) (node (lf 128106595147973) (lf 891802896575283236) (lf 128106595147973) (lf 128106595147973)) (node (lf 68726792478765) (lf 8560027923010472411158) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 86321931657363) (lf 100065222246416) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 138550008840236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 114912724066449) (lf 1130537662727225452) (lf 114912724066449) (lf 114912724066449)) (node (lf 138554908639412) (lf 127557845188696) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 101715094462613) (lf 9297969744653746339864) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107875993) (lf 123157516910646) (lf 101717107875993) (lf 101717107875993)) (node (lf 778315) (lf 9076626821371245559816) (lf 778315) (lf 778315)) (node (lf 3547567) (lf 7674728341350577111096) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1409359877) (lf 3424537) (lf 9076843020541638803512) (lf 1409359877)) (node (lf 1269907) (lf 117657945423896) (lf 1269907) (lf 1269907)) (node (lf 2056381) (lf 138551887888456) (lf 2056381) (lf 2056381)) (node (lf 8389369933) (lf 9076734907762302648328) (lf 8389369933) (lf 8389369933))) (node (node (lf 110511187370117) (lf 3457357) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 92369580261406) (lf 101716168335525) (lf 101716168335525)) (node (lf 125907840344261) (lf 1130512368053829652) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 8560027918612425900046) (lf 15906676933) (lf 15906676933))) (node (node (lf 96217938911371) (lf 9297843639466133225488) (lf 96217938911371) (lf 96217938911371)) (node (lf 1417385) (lf 8265042157312772997160) (lf 1417385) (lf 1417385)) (node (lf 8560262142083443753096) (lf 1130522266074546232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9298226494919463764140) (lf 114360215797796) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 47830836371475) (lf 85772107743256) (lf 47830836371475) (lf 47830836371475)) (node (lf 105015777091751) (lf 138550143057966) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254295) (lf 6789068426640514777096) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986913337) (lf 7305658340891777351716) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 11074183301) (lf 3227941) (lf 8560262135479863541828) (lf 11074183301)) (node (lf 855771350710796430) (lf 92369446043676) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4094074925) (lf 1130481580922486792) (lf 4094074925) (lf 4094074925)) (node (lf 778271) (lf 90169349013516) (lf 778271) (lf 778271))) (node (node (lf 13624254603) (lf 3539297) (lf 13624254603) (lf 13624254603)) (node (lf 15637881001) (lf 7084369466302363254814) (lf 15637881001) (lf 15637881001)) (node (lf 126458200129735) (lf 1130534358420930582) (lf 126458200129735) (lf 126458200129735)) (node (lf 16577798375) (lf 129752305074196) (lf 16577798375) (lf 16577798375))) (node (node (lf 1225023080250851336) (lf 6715371526736136437776) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16308920467) (lf 7084360466799689891884) (lf 16308920467) (lf 16308920467)) (node (lf 130305886871749) (lf 1130517868967493702) (lf 130305886871749) (lf 130305886871749)) (node (lf 1941737) (lf 108863999754296) (lf 1941737) (lf 1941737))) (node (node (lf 118208171532435) (lf 6641584554839210524696) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653868811560468630) (lf 112162266251316) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116066455) (lf 114358336749576) (lf 135804116066455) (lf 135804116066455)) (node (lf 1711436585126035516) (lf 7305793448880598712356) (lf 1711436585126035516) (lf 1711436585126035516)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 9002983994349209714758) (lf 10134560903)) (node (lf 1026919682631049348) (lf 6715425576528734748700) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 4362592311) (lf 1130533257969762312) (lf 4362592311) (lf 4362592311)) (node (lf 141302345441489) (lf 8560027917512914272268) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 112709673787531) (lf 3244399) (lf 112709673787531) (lf 112709673787531)) (node (lf 11068532865973856059404) (lf 123155906297886) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 48933703852101) (lf 15838961772) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638241481) (lf 101165136543766) (lf 15638241481) (lf 15638241481))) (node (node (lf 10134659219) (lf 7527055287578597376016) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 109962706092076) (lf 103916265447589) (lf 103916265447589)) (node (lf 8707854109071898083468) (lf 1130531064315183192) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880275) (lf 114362497499206) (lf 16577880275) (lf 16577880275))) (node (node (lf 31337759301641) (lf 6715398552731947221016) (lf 31337759301641) (lf 31337759301641)) (node (lf 3825639465) (lf 7527172402059630149686) (lf 3825639465) (lf 3825639465)) (node (lf 123709622509721) (lf 7674593206973476683784) (lf 123709622509721) (lf 123709622509721)) (node (lf 141304157438144) (lf 8560118003799113007142) (lf 141304157438144) (lf 141304157438144)))) (node (node (node (lf 40134926016521) (lf 3506497) (lf 1153049062452035672) (lf 40134926016521)) (node (lf 1035927981531652230) (lf 112160655638556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1581121) (lf 1130538755796418572) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 6051207674188580175886) (lf 1876069) (lf 1876069))) (node (node (lf 7527046286980976582794) (lf 3359103) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11745452199) (lf 8264952085320225423400) (lf 11745452199) (lf 11745452199)) (node (lf 114912455614601) (lf 1130537657895387172) (lf 114912455614601) (lf 114912455614601)) (node (lf 13429788191944845590604) (lf 7969822184643240591382) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 99516339658901) (lf 9298023783451228373008) (lf 99516339658901) (lf 99516339658901)) (node (lf 1499191) (lf 7084369475098456277038) (lf 1499191) (lf 1499191)) (node (lf 15101206729) (lf 1130538762775740532) (lf 15101206729) (lf 15101206729)) (node (lf 974935) (lf 135254426697816) (lf 974935) (lf 974935))) (node (node (lf 119309428007063) (lf 100065759117336) (lf 119309428007063) (lf 119309428007063)) (node (lf 864792845495992488) (lf 109964048269376) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 7969876220142187741192) (lf 1810643) (lf 1810643)) (node (lf 3293449) (lf 9076680890955053170744) (lf 3293449) (lf 3293449)))))))
set_option maxRecDepth 524288 in
private def p32558 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16c425f4b3fa37e2ed42238b3ea37f10f421b8439169546f601880ab002603f20e9c1d31d6a079c7a141d383ca07ac75d41cf83a600540e751bba37646f4791828f1e8946f614982951e3146ee6e18db9052236d26e3cd9d1b8e0d346da51b98076095a8dbc4630c72452a8dac3dd078a0f5c4fc477787d20f944f747738eee19d43b951b3802e038c86051b18c4e15fc8d7c7d70ccd46b630f80d1229e1bf416f88f910af238c42b51ab8ed230428d4c22d02be43028d3c6a704bd469605d80f8848b107420b86430489468e353825f02f6006407184aaa34311dc1da519f82be07328cec6d923372334448c8ed112212ca469c87511a5466601382db0499465e0af8188a32b02ec09351938176048a8c8c0bb01f91e5e3da87de8f271e4c33c8796a19b087486686148cd7189425546698cd617f4334518f87262414435c8e910d5463635184aaa3171e443c783b30b8546261d485c28463086c11851878c86198a8c2c2cb003145b6027916ca3070e1c1345083826e3dc2811c6bd0965406681187a90f4e4062811d0230f5a420a8c0c05b096945fe19b8432a2fb1e7c3ce9014a2f701040c25179908a1fe28bbc1650b5616528bac96f0ed2264a41ec83d22e723bc3fd5171908a23328b7d15d114145b6259808722d7224447687f8a2d3005400b8124a2cf13bc26a8c50a2cb349c1a38ca6a2c7143c8b0c03709511d7e33e87b70ebe18528afc00b107623b43f048f388c2120a3f8c8f30fe222d432648e791ee1ebc3f9c7f311cd45764768890a2b70e1c581515980be02b2487c91d122e068448751558f6e45528abc68509c212628aac75b0c29454e1a386870056093a081c15f030903fe07f800f020542ee23c90baa297452c3265151842e11a40cb8238a0eb118483a514f888e1bf43df514d8c9e452e2439141917622f443f4243843a090a3e5c5a5115220ca15bc62b0f9506363da87c90f961d6434e867c830f061c008818c816b00d43528367056e0972059c0b5001a02ca89cc05f016544ae02084a48fcf1fec3f2c00b0fce1f92376c6ed0a513cce05f853d01f90ab603682ac9e63193c76ec7d51d0723fc459481f91d2207a156c5bf22250aa634c84a280ef0e94156827c80e7012c026804f0092011c0398e871dc23cc418191451ec601dc3668f670f463cfc152812b874a09da03bd1451ec6452c13f8f3f07661e8c7b340758d0e0932039c12f00960134024804700e632b473e8edd06061b3c09584c7221e191423c824280e704dc0268049008e01cc7448f3306061b3c8a2910f22963db41d98f410f463dca039c07500e601dc097804d0092011c89586cf224a452c154914d228a3a0c74642a98d9e452c892830305523a0e74587ad1d050aa636783031d1a13f415491392281453688786cf0256071c263514b854a45261d2827ca27344e413e51478d8609f28a2c6c3055209ea8a1c33d0865450627e913f8d82131289ec337076d44ee0208188a0eb10f4243500ba0ea402c80687a1202141d689d906b0f4a41d289dc7ad0f4641ba89cc1bb138921b6470886ca257011c8958f35008e44a479b913b098e1b2c89c513b808e44a479b85bf22731e8479c51378086006289ac4f7224d2056477881491bb23b446e51338d4e010c253488d91622232898c8ef10791e563ac8794a25f0d0c200512d878626fa895c5b309f61302894c4fd224f1b0426151258b6613ec2625123807e0dc40c451218b621e5288fc019018b0884062511d86020bfc2194839818604923fbc8390c9e1fdc45f5115802e0752417d115105d446e36784c2a2331b3413e511782be072a2b9c5730cc54276314909ca22b240445951138d96131a888c6cf098d43ee10d90faa21f1b3c13f50f9843643e240bc8e1102d236647288d8950b189c3148a84a21b1d643b7510b8c4a155a884c62708aa441e3da87caa20b23bc44351038d9e09f2880c8d911ca222287fc8271169215647a8854a1fb42ac45a48ab917a22aa454c7f3115143c610d90f0a1f718b487cc44d0461427e316909ea1ef06d410850f18c5e43c287ac88711de233a879c21d04420492878c45b046143be3b484430f7943b63388790a1d743ac3d387a91e8543ae7a287ab1eed43a67a58f7d0f5a3e12873c80911f5439647f88f0a1c7240c870d0ab21a7110486950df877e10a418450dd81e608c286dc48521421f5286cc7b508b21c743e650d78f3a1e6c7bb50d5850e3caa869c6230ed21ef2868c879104f23d4413480fa18a120a3fac7f5101d2d9621e843916c9433e0908244a19b059412150cb90f2218e47a8862a1930cdc16484510865431e10a8623044943168558878a187114c0bf822ea18308c41168453031142fe1fb8210a17b188c3de50bb843a06cc12150b98d4612a2422c8ed108942de8508488825304a4009812aa16b242c460c48311031fdc44047e38fc6230433750b3836e084242fc8e310bd42c631f87d490b7240442d50af82be0062856c21d048942ae47a88f2a15321dc853c901105d42964848837917a20da47fc90111fd428e24390a191fe240443b509f843603dc84ec4570461426e23090998876085424380cd10fe089c404c7f51055122e41388f5101108be10d822e8913122c2048488a12f085430e843b0449425610b863908c608e2329c0a90425194632985f10ca1) (ReplayFast.packedGroup 6 0x4a2e02f926d8982476291ac4d509963f0a915c69f094d47e601287e49fbb1e947ee51eb9e421eb479151d99e46135478e51cd9e42134c78e4fdd8f5a3f728e5c0db003146b623c91a98c8642b28c5c7ad1f8d45f6314822c909304444248266a19f433c7e384d51f9943ae18286c904f543a68748fc709963f02874c4df09a63efa86ec8170015433e27584d31f91430636784c492031b348c548f5854a49b2477c04d239923b610d91a891d3086c86048e58d6a47e2471c6b50e4d238602d922a9197111c8d648c9a1d643a2463c067253d2316018929c917b01748e548bb840a47aa458c05b23b122be02d9234915b1e6c8be4225842a089211dc2170475229e31690dc844f0854113423d842e08f211cc217047108de10b8236914b11ec867488389ca4a2a416c88310592046441881082bb22f40ae4875917a22ea411c8bd10451fbe43a87ee900321d440047ed91621fb244cc8b11131227e471889e90a3238c428480d91c62032432c8e910c9204e47a88128fd723d43f545fb920217ea433c90110cd1636470858c866b238419a452391ca148a44ec8e51149200e47788028fc323b43f0466f919619ba439c8c90cdd21c6463866e90c3231433745fb915a17ea409c8af0bf51636453858c8a472274291441590e610523f5c87108290cd6430833482bb204c0ae400b8fd6002a3f4c7e900151f863f0800a8fdb1fb400547ef8fde002a955c6c7097d485e02a9216a3db08148f652a98c52461a8ffc05b23fd46663469198a047016c81142b78f6a0ada8a9c29122a544960369124a13b086c84e4a858c4a2a120b3c21f02cd1d863db87608457086c115422d843608b2119c21b04651bc63dc86f08f931ed43e447c78f6a1f1a3e2c7b50f89090610e8240848f0874123423f843a08fa3e6c7b50f9942f622490bc876701ac1d952498d96492203bc06b00ed487e033921ea21f01bc88750d98c564362953c05500b63a52952c42908460eda951c781127d44e6153814722714a860d58018a53f0a9c0a380aea53b0af494dc14d01554a661559254a52f0d74219529582be47aa949c50309854a4627c84c2a3970af40a380aaa38f015c92591c7239549ae272926aa51f1b2c261528d828e47d2945c02d24d54a2603192878d8e130a942c5030b620ef21d1c69f074517b632185eca19311dc864482b9056105445e8872a4170184155920a909f21d442752638516498a941c5ff0b814a060af8103003203b431685270ab50e661cc8432a4ff1d0c178527d8922101293dc6c50f1d45c68b886d8a4f31abc8cd5277806e143c8eb52758186049a798c6371e614466055800f024d0ece1d99118a4e71f944495271874e49be3668278a4db09f413d8399223946ce31691b2976b1b2c5da526b8d0a126a934c2a524a9499e8688480a4cb01bc88852638d62486a930c4550865497e15283a5080947e690b82f923f149761799182a3c71abc8f1525b8262021a92cc01f03ce022292bc59d096949561d29102a4a701a4263520d8eb21a8c906525186fe1e4a905c6cd2415493e3ac924d8d9a1e3a469c80111a61b62925c15903ba069a900c201240148662dd9218a3a701b48e9524980da16fc26251c980ae4722004c0090221491e360924580c6130a46bc8ef11ad490e11a81cc900b23b440248df91ca237a920c017025948fe1019201806602c2437c69924012076480886f08291ff640e88e10ff948f635f86e30cea1e4291dc15903ba00b40ba42eb86fe0bac1f6826b05e60cb2913d227242d48e62588084a46f0b04059522b8b3a48aa336c66d096512c64008875113612c2915c2890d7a48ac91ac38523fd48ce1019231806602b2917c7590f2114163608505098548b60fa80b0a45747a425a52298966489e08888071129489637186750f1d488e36182af241f1444907481991da206290dc38504d10e8e01e921a86af0d841ab8432873b1b9438042eb873a0e8c175522182b2069a8e9c6c10a02474a90fc30322890e6e1cd8432a43b0bcc09351d9871e47648ff91e9a3d2226290dc551094d153e2a785410c2948662db8614a42f1ad4259521581820b4a909c1bb0421230e47788c30cdd484636084f7241f1a64371520d86d21dd28c1c0bb028a049a35dc04d011b1aec8c1408b81160004046520b874e09f2904c023093516f62de8614a2e70b442194887a2e6221a903c0230b91481635d838f04d1480e3ac878ea40301048fd51ff8d7a09a203bc6c300ed47ce8f984b4a3fb16d43c951fb8a1a12a28fcc89923d2099a8fbc305228947d610382bd016547ce2cb8792a3e3003485c42eb85d60b8c21951efa20a224a8f6c00d002a47ae1b48188a3d322c442651e78c121552448c89111094796176855101f9478e4008875113612ca2d7c5af0b5618528f0c67b0edd1726347849a8b8f171c30385c8a23701bc88d51df8eb21a8c33e51dd8d46458a002c04b034e001404451db871e472a8ecc6b90b4212d23ffc8b10ffd475e0fe805f01610ef6365806309890eee1dd84210779475634b86e290932124403c8e5100d474e2d984c4a3a3004400681caa39f00340e651cd8512099c8bc8088a3971ac402b8268a39305640ed838504d2069c8e3c84b238b238440e437d80d2130a1bcc37d08320de28e1c6410cc5440e0379102a38306d432285c4976b)) (q (ReplayFast.packedGroup 6 0xe1494580a11d35029e046819f012e029c08386ab0d5e131c7cf4107857a3e6c0838f9d0d0a014414084c90f5a3e84281919d1f3d041e28792cc814f0af414084c9014e041c3ca8faf11624a2c9288fba8f2b025c2818fb10bdb444c7ee41078d62014414084c924c60e1442688451132233481187ad020e140c5f041079cae3f02053c051057a0a0426484f90a1e029c7d78fb1116223949458fbb1f6e0dfc36287a70f2a3ee2053c05124c6213444c90232315023615e819f050213240468e951d3e3a5c35880a11d364a9c8cd85ec8143140c967408d857a0a040cf84c9011a3bdc7768eef0d620284779902322ba2334053916f1de1029e28787ad1de9028615e809722263be2046c2bd033e025c05480a70502132474c80a1011a3f247d18fb31f8601548118e7b2516224c44d837f109e0744133815702be3b2c01687e5020e0f5448c408d850202347cf8f9d00aa1abc94f84b2811b0a0473d808d1f5e4a947d6408d80a60a047da8269011a0dfc7e5902322ba23348b787931f893f2e3c98fca9f6b21344228899119a408c5f0d16f1f7d028674c8be1033e3c8c15e80970152029c050828109924aec7d78f9b0d5e408c945915d06fe23340e8801723ca47647da52bb8a1e4aec966c7ad1f414aee28780970152029c0508281099239ec3d68fc720464a2c8ae837f119a074400b91e51f9e476634086d89d330af40cf85031d323ec41568fdc9d333a647914ea18c4a155274cc7ad0f460ab47ea4e578d6209a44228e9c97c30af40cf809701520a042648f1f17c23a8472b91d9259a3a647cf92bb1f394b3672d8e551cb24ae635792a5a0464a7e8ae8e9d919a45ba74cc0b900a639ec74e8fbf00523a628ecc4c9050202a4750850f0f5a3a8a72bcfaf1f363a7472b4ea39f8e3e8474e8e5c9d433f247d18e5f1d3b014c05c813320464a2c44a837f100e073c11a810e97c30af40cf80970152029c0508f1f0a062f8274cd0e9110a21143f0826902ae0dfc0e84be19d323a740af8be1233d3a767598f1903d23c8274cd2b112352f860e8801908f20ab485692a50c1203122f6c6d922de1a0c3d68e991d42477474e419f9d46067c2f68be11db543a6014929e98331d6493d4be1941e30640cd819917c24b345664f27833612d23f4c417077d04463f481109d47067c2f590e89cff18243334e7b8d621af47e442af8d7e1b8a0cfc19f029a4ae41038f271d2e483c2f691d9033e00c473d82af1d3e1e8c75186cd0f1e1ea43ac8ea09cf739fc74a81d71d36080c1038e9725aa3a7c1608e97070a39ec0ac8e9b00b2408c44b91c5034e168475186bf23aa0de4750834b176d3c9e95c920f23b2067c01885ed25ae053410382af1e3a015476d8f191e2e0e1481186bd1136213c793826aa5af00c496b814d25b3018415380aea5af081c78e8edb1e323c8c78b92d5870a0a2c94552d3889a08ba968c475047d4b3e3d68e9ca59b11e411f52cb870a4a2a95cd20f23b24ae2961c33902cd476678f91d92585489635f9224a5932e540d08b80855f0abc03080aea3b3067c01891d9258f1a6425452c592da0f6c4bd51cd8676059a874d20f2399067e0cf8e80870f18b4116419f9c7e3c7c2f6838721d2080c96192b1241e3c6c76d80b9005214c40288c1913020264047911f159a067c78e87e10fde221444d866ca587483c78e84cb1e351fa640387e8a5831824331489180524a7c3578890a57f0a9c03090eaa5771abc02a802911224a7a874d20f1e3e0e1c87492b8a53b22744444ef99dee3bbc3d18ef8a1d343a4031913f253a3f042708fcc870f0e1c95d8203040e47741bc8bb7257e3c6288fc2410c0e447a95fceb306963ca295dd20f25754af63218240a5770e1c95cc5ed2566306295bc0531d6638fc76d8159004a4ad605c87e4a5673c74790859d1db549b67d88fcd05163e82907c06309813f767ee8fbb0f423eca1c3d1d90bda3c7c936808f0126018495982072562483c35f8386a56749b403191cca23f08fc1208421084618240b3911e870f0eec78c8f17070e25d2936d1d9058249b410391dd241e1afc78c8f2b0f3e3ca2936d1d9227e47368e68f1ea3b33c7c936806323b149b69368f1ea46b149c0624cf799ee33e430a50df88ee437a1c3c385070e3be2867c531093119b633684988bdb48d402f90cf002207440e684790bda00c401b92b6a46b17b4867803125663c7a2f6c05f246a44fc867803700223c7c87481fd039a074423c85ed215948d695a805f219e00440e881cd08f23c7c01b8031246a4ade78f90ad0bfa18242ab8c131e3614c471f52b59e3e433c01b8031246a4ace04c898125633a040998e3ea46b017c91a52afa1ea45ba91ac4c1246a3f242708fbea53b13ac26f8fc2a19f017c867929d016207ec78c529da19e4a72956d16f0d0a00b4467910509354a7615e8f18a3d71abc259516f8d0a1b622b7d16f0add433e78f90cf23d60b048eb528ba04647a68f491fea3d73c7c867805f09823c8474091cd1e3a015460c859b1e560b0405783b3025e3c5c8118895100e053471f80b902223c9e17c87331e4d433e02f84c123d6475c8678f211e3a3c8c60c8b1b0b360a2c79583b31e2d47ae02f84c1251647ac0fe929d01594a7e2989156a53b0a047408f1d1e4601543578a0f09660a9c192889b1e2e2ff442783cd23fd) (ReplayFast.packedGroup 6 0x36a677d8dad00b601646d44dad9df6377402b8dac9df7012c026804f1df549ae02684db0d7a02248b584b4a33f07d48cf52638d36498601a825a845300e40c5821b04521852857c065215d496e19b9260a483019492081d490bb1a1c01087fb0ff244c44228075049e0d1421f82c705f901ce044807301150bf6358804d068a09a419884670fd6217417e525980d24a1a443c01f24b2221c93552578686093a92ac0392396062a429c81d10a60b7a928c03b04b544463539110a49f20f412742b9807e0ae23aec64521590d063ae83409cc31a9c0218e60a29301ac8a45243807e1a941b8825ca43b00f4252521b89ea12a2906c6a7008612aa8fcc879090947be35784dd00421a1c7ee51d985a610ca8d1c0230111467633d86730ee9466e00e804924b5462e14f9254a2b316cc27a90c0a2270ac41b3825ca223010c25450cf803a1ab409b8fdd91a6021a7eac53b0a8a3f4e2d685a70c293f4618191829f970be41a24fc9a34603e27e3c1d901113f16356919c9f87010485c4e638546398a15cc2b90d363f061b2825c9f7f01bc89a4fb186923ec27dbc06d224d3ed6349849889fb1b0427e4fb18d22093a7d7c693219d3eb635a801d026e45b27d4c5250de13e7e19b83b89f3b0e145814f2580de23d278ec6b7009a04d417c808722f2099a27ec4fd06f93c6e36085010dc53be60a581269def01ac7314ef585ca23d4338825d04b60d54170911d08660e7c13b42e585ca0d7c12b4ef38d9e09ea778c2e108653bbe024921722d60212776c06101613b6e0fe91589d97126487a86d8914701740a180bb11453b2602b921a9d8f1a9412e4eb3866e11dc1dc4ea38bfa171274fc67109853a76338825a9d3706bc0b34e9980be07ec0584e978d36096a732c6070cc516f62dc85bc9cc71b0c34d8e6184fa09ec12e90c904b5397e353825c9cbb00dc28580ae9cb71a9c12d4e5985ce096a72bc05f03f602aa72ad2730dd538fe01a82569c7744c41e4824e998b018415380aa8a0b018c2824c19806e1444057491182fe21a6229862d045d0d16358828d04cd09363fd87f922622114127824d04ce09a421f8345058e119c3f588690725157e026828d24b115662ac86010abd228e35e805b108a48741334123803206f40914891a55e43a2375c05924ad000e0018e8085d71bac175466d805214c433648138c9a204c45a466d8ada228c450910522ba19b235cc15f2275067e19b8372820f1b3413d40a785a219f2046c1670031000e001819f1e3e041c448808d00aa13249058f2b0d7212cc44991050556018479180a71e42143c1038f1b21d21e5471f48bb8efe287a448c003011a3c6479187a30f523cac9278f288fdf47bc90b47318f861dca247c363091e101a175c0bd05a5029e0538f22820f000c78e80612221029e74f87a124163caa050c885012f457481140039d02000c046c7491e59000e046819f012e000c05080a71e2e3c84791819f0a1e132478f90231136213c44986bd00aa041c097813325623c6c76d873100621e5493180151e3222ec1754107833e143c2648f1f2046224c8828f1b21d2041c0a68e3e820f067c2648f1f2046224c88280551136213c2878f1b21d21af40838f190fde00cc05591ed05d733146638e3f1e521e6c7958f2d09220baa3f7cf1f0e63441495b8eb3005a455c295852f1d2d044e2979156820f0a2c94583d51221029e78b80550992408c44d884f1e42081c0538f228143067c05085031e39028604b8f208007025c046819f09923c7c02f8c190f2a4ac405080550fde000c7d188911ca9000e0cf849500aa3c7c02f87952562132435e90231126225444d9105100e213c72f8e3b020e043c089800305f2455c731852f1cc21cc473247ef8fde3e842878f9c8fdf0154256805f0f2a132435e90231126225444d8807109e397c3f7850f1cb238ec76347ef9d461fbc93640a181423e7c2818fa08143028460c805f00a6395c2818fc9020e396a72bc0531f9a041c72e40a19cae140c0504e579f8e13e47e04c19899207f40fd8fcd1f4249b47d887a90d62014c3d18fd31faa30647e888e505f23f1c13384f9108a3a747e040979cae3a6c0cf85cd092a145479187a70f423cac04b8f289caf395c78b819f0b9a12b428a84c91d313b1e05c810e9d333c8c74f87a10f4e3cac794920d2046225c8e284ad00aa173479187a11db64acc7598f2b24a2492a72bc08d1d8e395c7d187ad0f423e6c7d48e991f55395e78f805f0f2a4ac40cf84c92046224c44a88071cad3b1e0fd8e9f9e461eb478c4e9b8b9a067c74d85151f86018c3d091131f893a6e0cf84f91e393a661d4927c9d2f3c9417691bc85d7101417584069c7744140298235039a073c8cf815706fe09ac08587e51d2e39640168e3a9d2f43a40128ec68fdf017c0fd88c51cba02e40878235039a467c0ab87ef1d91397e02f87951cbe02e40878235039a467c0ab8ecb0fdf00943f74e958c4e1f1273dc827212d395e0298e3f0172043c11a81cd233e055c8fc8eb297c3106c11848b180ae498a083c0b921d200a408388848f2b00c494d45ed8d8e131a083c8050fc2043c0ab9242814f3c649318eda811b0b0404640a18a1e3efa04bc6cb240502360cf80970502132415e808d01423e8c7d992cb1f92140c2f68fcc8143023415e8281033e13240538e951d2e))) (q (q (ReplayFast.packedGroup 6 0x45660369158a03311d48d45017a0321e6c3d187a1202d229e10d88a6914b0874452540986ba502a9b6c6a32811396e0218e5a8fb7113c3ed52638c5e4db215dc2bb24c5430603790c0a34f010c8d3543b88e2429c47f943aa87b11d49c8543b8c7e50bc11c8779031e17121a7c34f05b94eae31093aaa873188424290d1275550de30e84410bb2193487f93a8a86b08c49d380fca86723f4a18c88120e950be23887d2a59f18ec967542d8c7611943bf935b18ed50ae21c8480a6fb128c316937ca85318fc85388ff04720e243e9454d8c421532a13c6cb0b6e1312a12c6370c9921ae22b886aa84703ac9a354218c6a18743264c7787ce122263acc7718ea18523e5c7cb0471507e11d8ddd027d05d605c802502e9507631e81990471506e32187dd0ccd506632694179d061f4a2d2c5a50fa550560d984790769504e3118226a8230104989540f8c5a08c2a06c71d056d153606782268a7f00d41599344872f14fc2a68614872b0e5c2078394a81705841a04345809a0d12a04c0410955491e2889246a80f00bc349849aa80b017c0af81f503a131ae63581311905500e1a6824ea79b1a7c9e6540180b63f129ffc2f9071e2e028b8d17104cd239602d88e4a7fb20ec40c81a6a25f075c89753fb8d0a12629e2c4f327890bbe01d82eea7f3010c9a240098012069a9fbc12d02a94fd60dd820ca59307d405542ef8d420bbc12d4ab385f24b24559534585d24d12889c6a522254fce41e9152a7a71a8c9e953f189a212ca9f7c14f006202ba9f6c29503be022a9f5c285010d212617c86b710914fa62f185df097d4f9e31f823aa7cb003409653e3a53a12629f0c681051a1b629efc06702594f7621d861d236d4f6e31184490f7d4f6685484849de701bc77950cf89de1a1c14990cea1bb18fc98890a522a13eb626b8fac82eb43740ba48e189b623829ebc1e10b3a49aa9eac4f924b14f4e28384a2a7a31ad48b65369807e4da29e7c0d5129d4f362838547094547be02791eea453015491453cb809e12d29e4c37103154f1634f93c4a78f0e9c3c853c58a8e129a9e0c04f051e4f029e1c289278307ac04453bf85f22e329dec6770e3d4ede9db9198a77713ec94353b98096076404153b790861ffc03953778c724dda9dac59706fe488602581d924414ece361827aa76316c41dc53af88c61212730c6cf00de39829d6c36704b14eae06a82268e0b1c14387867c84df09bc36853a98c3a4b8a9d3d0f100724d729d2c1bf038a00629b4c37126d14e8e3b5876d0cf94e8631b93211d0619329cfc07b02814e7623c8645038e090a9cdc6790ce21dd29ccc51f0a2e1b0426353978c3a4dca9cac479036608fa9c9c645036a09029c8c645036a090a9c7c479038608fa9c6c61d26e643fc326538b8c3a4dcc9c4d0ff0c9d4e1e3289385827a204640888bea70701fc0a0538184663f0c2ac537f8db612e428a537d8d463f0c254937b81e608ca9bcc60d0c1217129bbc23b26eb20bc3265373888a0334113537189c61384718503da07a381c277904aa6df09c41dd536d88b61f22998c62f26614d76317935ca66710e4999536b8c5e116c3e487430f993e966ea8fd9051a3e929b4c6a504bd4d863179360a29f18648a7534788a64d1a9b3c61925e2453a98dc63d26354d960dc8210a6c718a4861536182fe4d729afc0ed21e14d7622d822e8a97116c878854b056d4d6e85087d2a6b303b411653578c82177c33153558ed2307a3edc6270fb50e4e19883c902120e4a9a9c61b21dd4d4616388caa69f16440b3534d806602ba9a5c44f220d4d260338276a16311c48584353887e092c1ef8352a68f05fc11553458d42096a3edc7db220d4d0e1d2806b222d4d063d792d70fa54cfe0358276a67b1a8412c485f90be4cee13182fa869f104c1a75339889a124a99bc6a50d421f3299ac0ed21f54cce16382dea663116c883532f8c3e453a996c70d1e664b92995c6410ccd4ca613991a08e23119424147078e221c1c33e532788ca4c1631d9304a64b1dfc455c4650fa5169645585a4a64723fc990c63725994c7e0a380c4a63b18f447f931b88e24c12984c4592611039e2bd86250cc5037607380dd00314c6619b8376a62f18242ad53158aae4c4e34f84a8901f10f440787bca62318fc966530f89064c3686287be90d718a484e822f007203840bb801890cb110c432439388d218f40d08783047a0e4c4358832a617177c33453098c4e4c2247bc45711ed23ae44088eaa6131f5c97953078fae4be2982c77f0fa523de31492ae90cb0d4443288f70f794c0e0bf8376a60303ac87852ff84c60e4297ec0eb04554bee198878104c60e44435890525994be62c2866897c71dfc3c08be2a5ef19042ef8664a5eb4b042ad52f38e2a441a978c8fb10ea192a977c3690ee54bb632190baa59711ec96552eb8b9e1942974c4710fa6429411d52e78d9612fa972d1550ee94b8e0b78224a5c3240c96fd0ab21dd4b7687287bca5b71ebc96bc7f312094b5631492d2a59f1e243e952cd88d61e043e952cb823a46a295dc6c304f122ae4558908a56f1b2c92252b38d4a0962958c7f30f65227e29486148a7323e444f8538a55f03ac11852a7807e095a94fc18f0ef20ee294dc69b04b149f631490f8a4e718a4118526d80da130277dc47307ea124a6eec80d106936b623b83990611) (ReplayFast.packedGroup 6 0x1c4c3e2558590ee560e47f9304ab03136c35e88eeaaff063c3bc872121bd55f6360867c974f0f3c5d3551d88f25472abdc75927361e42abcc26d21bd55de23290e1a1c221e4a0ac3db0909431e22490c6a31f11ac3c4918f259d48569ca81b3242a5052abac69b04b955ce85393e6aae3434c8729304aad755ac86950c7904e42ac863834b2179512e234944aaadf1da4a50556d8c464b849884e5f8086397aab5c8fb10124b8aab4c011002a02aaab3c3692a555446a888f44aacb00ec01c8372aac703fc729551788aa545c2494bfb8f022feaab0d52710ed5386a5e94e101f9557e47f88aaaabb1e0496d555b801a0612aacc1032a8552f6009800d01f9095612a94bcaaaf18fc2388238a85311c4a14555580624b629f3c47127cd55462299550aaa7550c01a8372aaa305fca9b9346aa9f0c4c2024de9851637a2aa6c2cf01c648d2aa5c45f090155160639544aa931a6c34b8378aa8f0aec1bc554582d208caaa1c3732a6a096a8b9c7b922e5070e0e181bd00310e2e235863f28260e2c11c4db79b8636dc1438db4aa8300340935517aa2e498a94ed29d0ad554fe3b287e2a6f718b4229937aaa7b1d64876876eaa774284a9cc439090d20ce419881f03dd51de229821b0c5a244445391b328ee50baa9bd53524a20dcaa59c63f08e2429c47f94b2aa6b0dcc3528376aa671de42e55451866e5142a98d475086554be08492e885d70bac219552d80660612a95c62b0e261f32a94c909106e5072a93c8ff2825527ea4f82deaa4b209c43c952388ca121a1c8c46711fe219c1c8881caa43434463b54f3889653ca7dac52f1f69547e23a90acaa3b19140e38246aa371b2c3c854f38fb2124a3f3c7e701115286a509446891703342455215a9e60ee26edd215086537366ed8dcd0522378aa80d501020e0ee2a8cc82508de429ca3254eda9da36e4797828d1e89545e1b4935c8f9718f43e555158c5e4d741b487ccaa2718bc87882ed0f9954461438f2eaa1f06dc994550d88ea124a635cc6b1889542e30480e101895426224854caa0f1dfc97455058892431a5fdc77f17f5540e2678e08aa030cdc1da54af8892188ca5754ff8486019485654fd88a2060c078822aa9f702aca7b8033045553e68ca823ea9ef00c405554f5806202b2a79c6cd00ce09eaa78c05d2329122ea05848b0271429631e8471259e068485254efa9de0a3c1448f16a9df36dc1418db4a9db53b414582891b8553b679b82951b6d53ae237930486b30d64219511980ba44627d5cfe11bd20a3c7d554e985223c5aa73c06700d639f2a72c05f048d538e02f81d0a9c300440e854df80c2041aa6ec06104f9536ea2988fca9b3237446a54d78c3e14cc3df526fa4de443c13b806b0b8d535622f83cd0909534e0e28240a9a30ce40af8372a99f10f43de54cd8fbe3d3aa65c79719e120d642b8834a99317e43e954c790ee12221c8c3910fa153160da820ca9871bcc16f53838aca4e0aa60d4910a9952fe21182f085f7098408282faa97b06041b942b78e260adaa5dc43b0a9952e602e8065041552de0ff8242a96b06e425d85c6a14b429411c54b3a8264a7c11c54b187ca12227fbc5371fed52be3df90e728154c5e2fe9316a95b185c86154658c7e5192a3dc877090d4a860d892a090b3017405747f581ee51ea09ec13d0fea2162a55c4dd2019526e433885b04c60f2ca4d54a98426083402f80ae8723104c17a8390a94f11b411d54a58c461124a508224a947178410854878242521a9bdc18326f5528687390bca93f215c414549da9324d1aa4dd2ff08260bea8c9d193001a4642a4cd0ad0176517aa4bc76f06ed52568808700a92705ec0c18018a9234344243548fa152121aa46c487291742a411d5489a74a090aa43c11f003152160bc8018a907090c86681d0a9030dd41bb947f807e096a411c82310fd51f619c8018a8f718b411954798c5a114c453822f114a46cca3bc17b003151d6292852705a551ce1678308a8e300f428f546b845e51ac118546f814e10caa36c03b1d2d51ae01c80fca8d308c411780392321519e8688488a8cb042411d5443a8860deaa31c8d9107d0b3621982cd0cf951869ec9150a8bf090c8568065024d3bc622883551de1517601e84aaa8b7005c0e8545980c209daa2bc355086551561f38f4ea87f1bf4a1f48cb88c608ea208c43d265e232c47e841128a72204243545188f210caa27c2cd0de151361f384849cb300ec72c544b834218f411c5449910231daa23c62326e551161f18488a88710a4178544186b20bc2a1fc0d105bd50be229822ea80303449cf47298e521cac33e53818c5a4e02336c4cb0cd93bd614f8ef49f93010c7e453e189aa5002424c05310914f0e35893e0a78301349e153b789b64f02913c027276d221e27288869e4b1b3c7924fc580aa489a77bc4d51f890a8e1518ef69123138444851b3801e46ca9bec6a326f9500e3489402a7e3013c9f853b9803e4ee2974c63f25d14c0e2299302a5c711049714073803a01ca2afc4f10abd47be14991ee9f9701347e54faf804e3eba8f2c02d0935086601e91e482bb08640ae53ab888a4eaaa09c63f285d4b3e23592cea8171124a094fd180ce3f427dac02f1f694eb635293aca40f139c90345c9805a17229a1c1f72685467e02f919ea55f115c957521b8082486a172c2b105c9)) (q (ReplayFast.packedGroup 6 0x14bc94e566f80c20aac05742a180c200d415080aeacdb19647e9566b889a08aab34c4cb0a5e1a2c259800109311c0637282db0e01599e1b291b8a2e31ac48b84f179b6e0a4c1468f16aca3119430d9650accb118c31c914caa970f3caa556638c8611d4121449b80461a2c24d522d80be00cc916483d907a3ec27d5c42b084a0ed26eccfab05120a0c6ec566181da1562b2fc05d0159597615a9658a7d700849f5565b85ce396ab2cc2e728d9460635e9180acaf3c6479782851b71548ea489096a6b7119431d935b2a4558a6b1488aaa82f18dca0b555b802a556ab2ac44b2c46124aa44c4752911594e0cb84691bc155ceab98488aca310f4a129419116a22fc8558881299e1e7c242564f890a4504328564d889e1f6415b564b8786120ab24c6c1097d505632891412829591e30e892aac8b10dc7d4c3db21691c263848fa8ac8718d42e7864cac831104112561388de5062a89c4592a254ede01093b6a367086c8d955558876584a11ec469047954360a69554a8071134a8653a98056500a2c9c44127510cfe19f85929cab008478f424d8056093217ec28d05f92176146885c869f10fc1a74b7f80b23952091c065024511ae2358b7ea4cf10ec9334edd8c6e3b74326563f8b6658cab1ecdff09c2388aadcc5d92b7158ee2ec89a8ac73005c0c25613888a584ab1bc013001a0402b1ad3ab1699499e9338226867305e419c55c38212570a873d0e7265d529e08494a6ac6701b426256318026003407c482f905e193ab17c6cf0cf958b627789429fd715447f543b3876617027f2c293050a3f926f5cdeb099e37b27fdcffb09a24012a21d443094958ae23291f8ac1758246ff960b1c4558a6ae88908a82f505c32756278c6e22aab12c4212159588e210841706e9588631b84652299587e328961da2821222b0dc017002203f2b0cc5371c8d585e31787ccac2b1194798561388922d72b08c4e92065514610e9450ac1f524c117560d8876089ab04d609207e134482e560b899e382ab04c4dd09d240aab03c6191805581630c8b8eaa4710f4a9156038d421c7a19cc5910671580630c8986abff15a42b38c14ab7f56fc49855fda266128c89586a306f157ee31790f1017650d28f0c69d23c21c7aa40d4810cf21dbaafcc6970d360dd2a8ac4552a2957de30d8c10abeb01041bc55f3a15254e2af8d0a1115557be23294daabdb43f43de55eb8c3a186454054438086510a537c78114dd2b762e78adcabd318649d05439888a50e2af3c45527461f32a0cc637283157963158554abc729449d74937831e3782490c93112424eac49b4e9b819e28b2074c0e900310ce619c8e9aa77b19c49de55e18852106caa9494592464eac4a255df9eda3dc43d48f40aa23544478c42cd88a20b32ae0c61b0c3a2a3a7fbcff7201d521601c9484a8bb414483584dd1c2d515e78c82db1e8d4dd634f84a29fd71a7ca2e4fdf8842105c1bd4fb3806652140584fa3ab820f941e78a9694a310ec21c843d14a13e6e7cd8fa31f66391a7e6c5d91ba53ece0988dbe909302e414388489f4704cc09a8d849f43018c01a80ae905f20bc11c4f9b9d1238e409b8d8e9bc318e49ba82389ba7173c5124dcf86be515a6e6cdd31bc2373c14382931b9937866e98295051637326e7cdcf051a3e6a6e9cdd31bc20a0c1478dcc9bc33f7c1428df29ba73ecc7d182891ba537467e68dd1050e0a4c6f04dd19ba20a347d04fcd9f9a388c1428feaabbb16d4121544388a200f40209442abb716fc12155d98b9e303aaebd0a7298d575633c8594aba7186c30c8c04aba321d432749838bae260aae7c6790ce21dbaae6c5d9136d536e21e94db299d503e076940eab9742ac99755c98c9e20bc11d55c78bb22822ae2d3d90475570e2369376ab832a641e98abeab7f4cbc49e51c98d6e47225ffc5d717fd4bfe23392feab7b186c30c8c28ab7717fc0b355b98b9e276aadbc3770eb2525ea9a9496ab67186cad955b5887210f44ad55b3887a1efc4ec86fd142d516e009945aab630054006818a847b18f40d0823ca1a34eac8689538a16b119485a9304a67b396c99e91b90ab156be8dc92a704553ee61258fb8875b0eb488e55ad8d4a1dc2ad5cc370ed22f32ad4c0f102fa08aaaa0c00f2a81569e007800d024940961e49024a9934d740bb94c9272956961258b1696171e04585559d8c5a05f4ace55a3a16a4b3a595cbc907ae2caa97dd0c511e54b5e96b87b0a31f06848c743c5878a11bc97d54898c8a52223fac4570fe956861438e18ab3f0424a0f546588de51923e3d2b3267a1f1a1a8c43706a15676079822c969310dc21c8b48a9934e9ca43439191fe53241c8559b886e121a2fcc43d0f7d069647f81a50bf24b32accc58f0c291d7e365875eab2f1dcc7cb552990620b1c21f87ea87e711c4a94930486234d749d3818885d74cc4931845b0f6a086c23a950d21e24d741f9940906220c6c175557f820a55faa06c4592819565622c8432a1c3110487055938d461dd2988c017002a049a5edd0a126212e9e5ed8ba717652f6e1ed83c917b5436e23290daab2313fc05645938b261d82ac7d3910f25562600b801101f506a621b9414834b0cc4ac440078352001c0d254c188765302abbc43b2aed56361ec926725c5562e86388c0ab131e041c8556b8c4655aaab9d57310ed50562329414ab0f) (q (ReplayFast.packedGroup 6 0x10b430780351f42096cb4081531aa159c691f820706ed34767d984e109ca13a424a84c9000a1a943378c552d2a356401a80630162081c3d48d1c8cdf1a9435086710d0a0df474f804700da01bc0318c431896316462f8c63187e1ac439c8c610dca0be433793c918c919be3a9838f0cde09ae427826a9f6759dc264967118ba018c74f80052cee59c462e84c900c600d47d0842f0c2610b430792a504b609746868fb31aaa137c6af9681a3ae48fc0b3801901ba4c7a7d9c3430162075c21786130292053c6478c79018a014c00c8fb302ae05d465156778d36022a890c7b70d9644829d8d10327624302b3ac7351a9958be02581df234556de67387a9199555f628f84c2aa37008c08952a58f721edcb174005853a0012926c5b50f6e4932002c2b1000934569528d0b06ce344c9e4879b1a294f263db91fca54b1ee430984310c16180c3d08d150ebe1a943d38d12a4f71edca8d5279899e1722904c36718c547f636585b10f1d47a669c87a71a61476e34284e92411469e3cd8f8c9afb13a469747e58f3635f22a8c7b92d01064e0c987e486cf1edc3da83672b590ad63db878f0f22165c1bf819a800b001415a8cdc833747a48c0408b8f721edcabe400599960014159808b0aa2312c0cd8c4e9f9314ac7e3c03b05ce327e0a2919083370acc7e38c510f5a31642d98c9f0f6e066a7e3c6b10502133c9524d4b82be07e40e845518116332c00282810f6e1ed43d687a30f521544352876e99871ee430984310c16180c69d875f1a5915463db93e31aca35fc6c08d130b6a49ec026878f1af61b2c6a48ef70e9a3562045cccb0116352c3d687a91ac9022e665808b0d4e34a4b3b408b9986022cb3e86a719961edc3da8fc70d8a1dbc14086a7008612ac88885070aa21ea46ac455189ba025c46687a91af63eb49e18c7d0aa235da7e3cccb0f465a5c6a5c6a71a531edc3da876e99871a9c66587b70f6a1dbc15987a918c532ce02193c881171a9c1598ccb0f72184c218860b0c06022c628875f193f1e8c632408b8116327c6a287431a99327e0458ccb0d4e1ee430984310c16180c3af8c9f0e865a3264fc7a31f19022e6658005011601b4659860b0d4e180c3dc861308621d7c3d196751acd022e1408ccb2cfa1aac0028d07009a1e8c6a586c51a8e330c46688d1108a1ffc1348fcb06fe322c03291fd1a8213c40f5855f00e6022c64f8c73025e0b9c05d8fc89987481c9e14cb38b6613d42604cb18f6a1e6cae78d268f33007409b808683371b2c3c7400585660a043db8427085a0ed415a8005189a340c6908cb3009a1ac46588d2919863f1c68c916f11a2066c3ff8d1b23461b2c0f087990b62347a0cdc6b1009a2334468884522ba1ffc8ff84b50336468a7e3c2b3189a0ad46908cc3009a1ee430984310c16180c353875f1a3649e41598c4d056a348466182810f6e1ed48d38d271f8e094cad651a78d621a0c36c4fc7a34e107c3da842d26d256da661c4e909ba346468d86cb2cf932c61598005189a340c0268cb3056a348414091db109a1ffc18f8cb1099213a48888d1899631e6c6939369193a007c7e34ca98a6e1262002c2b5050200146548cb11a1a32f402686bb03be21343ff8cc31a66008c044967189c635548f9c74d1ae5330e15a87b70f6a1a9c3cf876f1add32c63d1800499530ad415987a318b9001615a842d084e0ed415982810f6e0014654951b18c932a63dc86130f6e10c43058603195234346588d150096077c365875f2cfa1e643528d050b62344c8d18d0b23e61fea654c04d11321b2c6b88cc31162077c42687ff234634ec6549207899244428d1c4e92345226602687b90f6e59f433e86a511325a5c3cc85b10f6e182c30787910b89226644c87b7197a35c46998d6f03be1e6401180890b621fec6af91f3a20a481a44cc7b7113235c4699879909ce16c46af48998f6e13c42748d3b224234c2002c2b5085a109c1da82b305022264b3e80052ce247cc26e84e91a5947ce159969b18a100166d487b7000a1e446324005ad0a00148f956858f6e1e446614005870a077c00288af1162350a002c7b7109621348e287ff000a02242cb80230f3234ea8f9c7b72d0922661598da9056a10b421383b505021aac44c8d0d189632c46838d1509ba5a743fc915d23e55a760ef84dd00e60224637801f05ce326c9b4967691330acc6d482b5050222643628d7118ca330c6a584dd1162077c42687ff195301cc04487a918fe007c6bf82e726d232a244cc2b31b520ad42168427076a1b4444c8385197a19c43db87b50f521dbc66048998d560ad4159828104d2212c42691c50ffe22643c985972d3a350c65b8c5103be001426484e9222234b2b4ec2b3096a1324b4d84dd222259c2b4dc4c9056631742679111189d2e0e3bf8b82ad3334f42688c66ad2b5a5469884e11aa159ceb398d292d2f1ea46bf56738f4659cab4ac4e509d634bab49cd5b2d231e8c68e568f8f463462b46cd2b0f46360ab45c5b324d95a26b4484d509c234b2b44cd3f099e34bab43d687099e136469856879a82139469656858f223452b41c6630f2d5a06363872cacff19c43c7567d8f721edc353867cacf71a242978496acf31e8c6be56778f52344ab3ac7ad0f4234a2b39c79b1a4d59c66a18d3309a231729f1c6850d0634e22b8c52f0d164f8c2b8529d9f6a) (ReplayFast.packedGroup 6 0x24046094ca98a6604cc2b6471f8f721ed4350871e8e5b1cb469b4ca780aa47aa650c11321ea3282651c77f16511c7e174871e99431abc8b749018db619f2445c02919511cee39d8c808d1f396463d40a19a524c7c05085cd23d202842e6931f0d1e1d2c25680dd000a222c58e851b1a3a1e9c35792ad194d222e698931e902f1e9c695468f8e96205c05085cd095a1a3c28d80dd0f6a34a46b793550f561e745dc8d211ae20d946ab48178d1e02842e684ad0f6e182c30787a70f4234a46318d7f051a2404689468f9a5202843a58cc11a6635bc34787ab1a411a3e34785cd095a037430587b50c1e347465191e51116205c65085c3197a167491d87691869328601a800519413306050803501ba001435793e31a1234e469786eb19823284698cd091a560282697c0dd112644148f28ca71a3a34ae3d68d269a3b00140a98d4c9a131e9c0504ca182a6395a050d31f19420284673c74d19cd1e3e8ae878e99cf1ea46954ca19a52339a3c7c6af27e11576027801f03ca022225ac0050c26182c301860f0e8a1572050cd090e96037400280a106ce32846b78d7f0d5e4f8c6558d13096a233436c828d1a5e318a25accab1a26016c35787b7108a457425a85970f1e1e4c362837f1af647fc90b828d1926318c289928c994334246c180a10e9603746508d311a3a328a698cd311a6532866558ca10e9a345a68ec74d1a3932ae3db86cd278d32863a6826106ce4f8c35780dd000a347465591810b2e1e4c1bf8e5f23fe0a347d98fc124f244144678ca10a26081c2f54fc19a5e313a7d9cd2f188132ae65588929cbf211c655d1051955355e6998ca31a631724442915d1a621b348118d0c9a631edc3c787910b2e0e9c8c08d0c9a3b1d2c06e80050f6e32e41b28205254e19fc33886a108061e3c1d385971a6234746998c5d1ad6343401191811126441417384990a6e31e2698c513197534766338d17051a0ad2650cd1d0db1028668484ad01ba00143db860b0c1e34c46b383671aca02846508cb90ce21e3c8c48790814312b43db860f0c16240468580a10b91353601a8365040255a40c4455d9ac239642ae4d298d4a34a2684cd09263d1e1e3c388c29a131d2c3a68d089a5f144c1038cba9a3b319c1468d169a131de465a83672d1932ae6c08d3d24f232aa65cc03f1f8132de3cd8d291ac932d66b9879b1b0131d6a9f88848d770a2435d4a97a2ba4fc22aec53718e9037626480dd152e15748998cb5196e1d1cb4c4cb7996e135c2688d2e996f31542658c4e996b0374264855d2266347454b8c511a5a138c69f8b078e8e35322aeca97000a157472d82e7160d157654b8c8d000a184c30187452cb21572646c0050c26180c2ab82ef0aa92c1e00286130c062c1c72d85570e7a1572583c6130c061c5c3a5855a952f2a5c66e4ab38f36319254bcd1d01ba334c26e8c46855f459c62a84dd1a7d037668e84c9000a00d406e82af2aea397c54b8d432d125a1c65d806100be32dc6838427085a081c5838d1a952f347400282af1cbe00d4aba8fb301ba017c0308153152e133c66e4a978992109c2168d331a0a32d4b4391f5160e3462157c42701ba0174305805f048e018468e84c9000a10bc216860f152e4fbca298fb30d360abc39983bf0b960c24b3884cb191a342465c8ab31aad59c621784270612182c1238d05191232d45598d36a8a74fe48994fb3ad123eca9f7ca971a3a4fbc34d86a72d12350a9f7cd1d0a7e2a5c01a84c9000a184c301825b05ce156c89996891a861d246a64a978992001454b8cbb82a602ca54bcd1d152e32ec3a58d429977037402f8d1d196e01846838005084e10b45838d1b040e4fba583c3c105160e141da8b06952f03740eb8343084e0174305805f048e018400287b5085a4c7c26c84cf2cfa0f041da9671152e107c2168cbb28a632d2b38c41f085a342c6829453840659c254bc385051622c45868a9710961e8c238886d28260fac485843d28a559f620f842d27de081c1018d192ce347741bb53ef9a3a13248889686a63f1d2c66e51f39a863ece69984cb1aa903762648005006a02bc058842f0c26107c21691f327de0374b4096711cbd0376309842f000a132401a80af23e64fbc00b80b11a3a107c2168fb3247e081c98f80dd2a6e095a98fc005006a1324309842f015e4c7c8f953efa7de052406251f3800a00d426480af085a183c00c967d23e55a062648005006a02bc68e8fb32cb70c8c72d51f39a3a132430986030a7e054c0a6855b22663ece7d991f31a82132c6a851f389be133469f4fb39a5a34bc2698d309a3b1324002842f0c26180c216860f1a3a47cc7d980351f42018cb2d853f02a605340a3855b018a44cc00c96952cfb475c91f8166ace34774b38565b800a3e84b3b8d332266054c9fc51f39a3a59dc264967d1a6644cc8f993f9800a184c30193f92cb6156a8f9d67d2cee47cab3ecd1d09de13c4658d1fd2cfa5a043d1879b19620d9c6ac874d1b015a0630586030f72184c21886a70ebe356c6c1c74d1b0547f63db8d3127fe47f469d53ff8f461e6c68c83671a713ece68e9207189d34763dc842f0c261edc218860b084e180c2168fb309d23474952875f0cfa1b1cb40806d00d2018c62183bf061230fc6258c6527fe3182b40cfb309d2347426484e509c25a0462a874d18cd5a06002842f0c26))))) (q (q (q (ReplayFast.packedGroup 6 0x323406e80050f721edc218866d1a6a35ac011853118f600ec24d8d750d8e19f43528d770d6a343c146804d1f8e0b9c6488257026a021c3fd91050b921ea465283651a451ad63368c8b093635d4002806f21d5126e3368c8b2cee35ac24d8d0f254a1a946bb87a71ac201bc36784c70b62469a24dc66d071210c469a853118f6322cb3b8d6b0142008c2b08c8d01ba0a3478e8fc7192110c61c48561191a10c438f8d348863322cb3b83890ac2323435d80a1004601c4645967707121584218851f22ae2214422866d0936322c05086b51a1e1ac4026826906fe1e048908f8c8d6b322c95286a51a39126e64580a10712158464682950e3e348c1b38d1c8863322cb3b80a10712158464680dd000a2c6438f8d6b051a446c68740a188620284b3b8c5105760b54696869b0712158464680dd000a1c7c72c8d4518e61a2c297888b111223641ce87331a8d10c60508cd307121584646849b0e6a10c438f8c5e8cdb0e242b0866c8863028465e87850712158464687b71a5210c43d387a11aee35fc35a86cb0e0d10c63dc86130862182c3018d611aca1a843cd875f1acd1e1601a83890ac2323406e8005084e10b42819285102e1e148eb91030a6232bc5ef8cc9071e33b23c2c00519c20bbc636473589360e242b08c8d0d771c7c6b5449b89361cd466e8ccf00c600d40028427085a1e1488192a50d4a205c87586bb1af5205e0318503250a02c48eb820707711e1667183890a5e33241c48561191a00143c2828b16491e163db87b90d8e19f43528063006a00143c285030162081c66547858f0a1cdc6b447858f4e1cdc6c0473589361ee43db8c5d18c21b1c33e86a50967318c3cd87a718ca4f2462c449b8712037400286e50936317462786810d5a14bc2598c3b112243a4442888911b2227437f8ca9187e1cd462583031de51cd614587e3189a1d9490444b38712313c29787210ac23234002842f084e39647e386710d4a30fc63187a718b212cc263806f189612d618493be896716c4559449b893612cc33886a5248a140c8f483890ac212cc352849b0e421bcc30586030f6a140c3a784b5102e124433187de896b0e2429786ad0d021b942b08c8d01ba1ed46b2849718ea30a2259c49b006a001412d82e70142240401a800504b60b5430586030f72184c218875f0d02018c1c4852f073a236c44690e9022631fc01687a1196e31a4281923e893700d41c486e501ba0014699868b0a5e126c12d8e5905aa12cc63c449b80c619c435292931ade0e24699852f0d161b942b08c8d01ba357cb3d888509361f8c35b86b30f5634346b8920b1a41126e3da876518510e261c487850142126c6a180a1160d126e1c4967719b90e263c284b5071234dc39a8d3c871312d43c2838909351f9602f92c88937322c24d8c610e6a319a24dc4ff2512338a1c4c4b50f0a0e2405096751a8d0e2625a87851a120374002838906ce1ce424d8d7a8d771e9c6b1449b8d7634449e188cf220a126a35dd103074e1f92337c28d009a45c21c4c4b50f0a1aec39c84fb0da603740028427085a349414a866f224a4ec41da8cbf1a222c0c1c488988d7712d43c287391ac61eb4692466f8d9659e225ac7850cde322c5c586ad1a121a0406e80050f6a31046379105190e12d42e684fb19960a54590874d1962008c44593fb0dfa2b9c1738c80896b342434080a101ba326c14a86d9119a234442287ff096a34e435292a519861aec68244b58d020374011888b27f631f46b286a5096931f606e802327f614ac14a81eb11064f048d18049195631f47e38c929957001435292431a55326e0028d191a3e349c44192431939321e3c2866f19cd31be356868101ba233c36c93c3052a340c95286a51a4e1e9c88d84fb1a3d310662687a91a52318a337cc8b1716342434080dd000a19bc46788cd220a21141b38d2f18de313c631888b0b9230ec6558c4098df0d9c8828d090d0203740028c871f963414689888b0b9231bc64d8cab85ce599a643cd090e42441468386ad0d020374643828d009a09a41bf8caa990f3414643888b00d2460c6374d078d020374217842705e60c241a28d051116008c6378fc927f532d617983449957441468480dd196a49ec24d8d3a8cdf0d9c68480dd0f72184c218860b0c0632d468387a71b061d7c9e48cab1a164f0c33791fc9a0f318c6bf93c31956344a65ac3670da61d3465a4c8b8142334a5c5c0a11a62054c5c585131a82322c3d68d1a9917028405a87a71a912e2e01a872101ba00142178427054221646838c8b06120be45c54d31800a3302697c0050c16183c367910300de462c1d384c3098e13ec2e2466f98b213ec3374d2ba54a326a68ecd770f364f247c64d098e8a1d346bc4cc189fe054c7d04cbd9a6a1a84480d3ff19851e160508d3f2cee355434780a11a7e59dc6aa87b90c2610c430586030d4a1d7c1b396928d6b1ee43da96028d1f35643cd87a71ab64f246a844b3a92a222a050c4b30142335a259c4b30e6e33c2336cc8d0e3d169602a81330cd912ce67180a1191a1c7c0508c8d199e1a3c66780a1191a12b406e8ce10d1614bc60985150b9a12cc449858ba20a125a259c6e50d161ad4b3484b3095e221402c863b11ba1f8c39387850b1611bc2d2473b88de186ca0c468f8d36037400287b90f6e240429785310d1e0014177873a9203) (ReplayFast.packedGroup 6 0x23349e182f58e8633ea132cb5f1991048e356805384d2211446686b480031a3c25980dd19e22d7c39b83c1000a31546258c61189230e424886b10d0e0a1c35a93e1119e23346289105226221140298c3f1876031c05d814518ba000402b824f00ea310c21f924918ca0e3413282f50dce0bcc3a18c5f1f6a048c01e8c4e8dcf2f443e787230906230c43b875710390e3621f838d06621e1c37386e510a531760028c49050e1ac435a88cf226230ec034868724ba45c261dc005189230ec8cc874318bd1a3e25980dd16be001415e8cc9198e0a1c58d405385f2014c8b844b39af2337206ecd7919ba2d7c6bc8cf10966124406e44b398ba12cc5b2868f09de1384627468f9afa3152259c2af096613bc3474c5d840e184c3018491057a304c20287430ab631746a18cf7806e129262ec427085a4f2490785b3077d304e0a691f496cb1edc3da86a30edd2d7e67887371af233746788d7922360a942488c5d078200145b28c130d5e2d7c7e88b1b0e8633dc6aa8c4918be30fc34386e5194e224c44a88c311be0c1c179877b24e231926aac0050526331a67bc00519fa0a4c6304c13800a184c30586030c1e314467b829316352d96a868b5f99e200142178613083e180c3da8c1d17fa1d0c93f8b6508ca156c5af84831826572c43c4c5d98ba446c6a1d68923e531763a182a5223635fc62e950d006e59bc18c8d8098bb0abc6aa8c5d09ae350a6c0c6130c06156c0aa84a700c219c413d4d7f854a184c30584270c063f4418180670ab609ec13b8671074a129c121800f025935ee35786b49af31d246784d77840e35d615e8cba9ae72bcc1e78af49ae300cc02f81f501590ede213842d0ef20edc8ad4d6f82c6433420b822e9adb118c21d861d2922089a6b4d075215251926b3c0b91f8903a606f80e89acb03948e54d639dbe36e40ec8eb49abf37b46f984d51bdd26fe6af89c307b626fa6afc3e107ce2bd239ac73515f5356600891ce9aaf10ec8a54d51886e50526a6c3f11d6535262e794189a8f16847b04d4588ca54e26a0c3db196134fe21d954a9a7b11e40d98d3987e23e7a69bc11d272934ce19b94b29a63512445f4cc38c36330a697c5d907ce34b630e94252282348a695ce7b116934a621b8d2898d7429c47f909518d622aa694c3d90909349e21e91b69a4b191444c4d2388761c42690c73f2661346e2398d1a9a3f3ce47c882f91d21319e31b8c669a3b316499043ad875a468268dc3ed1f3d346687785cf25e1345e41388b528491fc63f887be9a2b13542778dfa9a2743949974899823a2262687c5310a5e3932686c4632a71342e23084869a133d4cb0c8f6e9a0f4dc481e4d05a7124eaa673c1e51d61330e21e914a997f187421d9664997b186c21e9664996f17a47c04cb1a2821212655d2df116932a63899330994b0fb42494c9b88da567a649c31f0dc52306317845b26620adc4604c9188b24bca640c225104e58aa460c715286921966408ffb1be5103e1ed8769087a43bc43288fd081e2302647c7d90e2a4d2a646d0c5275d322e31680ed0465322622d823298eb112c63a4c878c5a4d621bbc45506ed32066f584dd09d23fd263fc77f0f9531f62688dc298f71dfc871941298f30f7c7dc4c75866e0fb41bb4c73887a5352638c46f1db931be232941898db06ec2e14c6b831e1de42e34c69a9de595a633c5670c9d318e3e98c599d06192a626c7490cd131068798c6a97bf12647714b8b8662463a58cc6410b851d7623a875c960f190c31486649607189c320866095cf11ec9c84ab38bfa08ba480d60909b613c4273902c91c7133426c8e0091b71394706482f8c7211a4417489988f642b2448c4e92a05223e87393aa911711ec12148178a663d62400c449104e42aca6b940a8f0b1d8c0b494a4873f00c4a384399873e0e623afc31922891cd60b78a408e5b0184900471f8262020a35dc049026a13bc043466d809619b235bc84522ba3c9c13446b58d0e1b62336c02103be0a3c04445c9817204c47e2455183f6538a25ad2ed2b1d126e345888a87130e247bb8f6b09aa3d8224cc4991dc2167c7b344998b3a166c774443182b2457a077d13301de396a1c4c3891eda13647af438989d6134c7b143078dca238a002c00501431d3467840058142001206ec60b0c065a0a050d3f92419001606e80050712158464680a100e2322cb3b8431060e1b3c03792a50cfe1a94875911b098e147c2d885e10b9a12648fe852f2a36222444e8b230ada01ec50a44999a6635bc6b68d71004614bc24c86e50d661d4c446887286cf1764b2843078862322cb3b80a100e20e242b08c8d01ba126c6998d0d00461a2c297804d0932221444788010b92021c1448d2106ce35bc2a88d6d096a1adc18345518e6e35ca25acc8f1a1a10bc21384b51ad90c1e699868b0ac201a41838d6d0dca1f8c3a98d710d964f24abe4307860e15422e4cc8b2cee02841c48561191a04d409b8c8f1f8e31e224dc43101420e242b08c8d01ba00143dc86810936341414693c30cde233417988450b9214cc6388e591f8e19c46448fcb0e5917266459677014201c41c48561191a03740028b190a3e17348fe449b871210c464580a101ba546c88288cf2786126c14a8d151a05126e06e80a108620e24a8d9105119e4f0c8b786ad1a2e1cdc6884431991659dc05083890ac2)) (q (ReplayFast.packedGroup 6 0x9561fd82549f734c744594fb58c362cb2658ccb10c993ece19d81ad23413e762ec860e9e4f1ed4aca4f17819e52ba1c8c78107213bf61e790b486a30f0c19883509dbf435479c4cbf8876118c31c8cbf090e04cca454ecd8c3a3b2e21d96209d6318dc9c44eaf8876548a741c3c1091139f639f8749266139ee220854c9cc757c42404e618b2a227a72fc477077d38ee2ef94c49be73d4c4488f6c9bdb07fc2024785a64621da1bac3750f0a0dca6f5c643048536de3bf935a9b4315fc8c34d83887a42d26c0c45f101d35fe30d8c8d887a0f6c64690ee9afb186c6aa8d79a1fa590a6adc5dd0cd1355630d94ce9a8717649d04d3ba1564d4a688c6390bb2340e30d864c9a0318dc3ea48eb8f5e23ac2444c898c5e322267fc48519fb23ac3d84cfb883e08ba67cc62525e933d678b8db71e6e0a1479147eb8fd647e2679c4412b19313e627848899e3186cb214ce38c7e3302670c1991cf9337620b83b499b333646d78efd03ca3aba66cccd91b42077c7664cd983b607646f74cd391c637ea07dc013001a03ea11cd3d90471333e19b932898cb004c0068c6499971884067926699933d347a187a11e89331e23090d09983118ca4794a6995f11ec8d4470988c610ec85142d185a21c22650c6190ace599264fc1990ba2378264ec47b023a08fa64cc61908c6325e37e8c3a990311ec5af4c658c864a8408c824098c31a5c8864c5d8ba21932623c44d0c5249cc623822e98ab16440df85c498a31744a104c4fa2821932625c46507ce4c148508d229893538c0088eda988f598c54d901898870334a4f9396987710f49868486987310ec640482383e6208c2424bbd8c8622925dbd0a721292eae2328b65886e188cac64b5f8c8646a485782429067118c4198238968301dc94c851496430e94a2c4af7813e025400c4a9b817600e48574a97a15a27c620b823092d3519c9b948538c4e190c22d822f24e64e9c8d48243017642ba3f8c1d90d1d1f3e03484c08e3f012400e871e8f0f3dcc74881351b9105d6a82817528151dc6312857b0ccd1dbe0d681b701d11b263648305073209e2374c6850d5a14dc76546e7807a3fac25586a30f991b1637480bf0a511ae6358804d051e008435c82690d8a0f5404446c58d0e38ec3fd46b9809a1a1c1478021108e213489887ff049e0f84044460b85da327a2b7c4c30cee14a2259c04d10ba0372216c4d50ade329a1dbc06325210d3609a916c869700fc731431b853a3982132c2b3198104ae0ff850727a617ac2a2853b0b5d048e54b87f8800333c400084b3069a0994095874d02450abe0fc86b88247048cb458123084e10b41da9121055e2d9418d8d5b09c234ea18dc31b09c25a4218dcb652d1d0abe0918427085a0ed48909672824710b415786d31a86477401b842702460ed4b3987b70635048e0fe812286371e443389162856b186c31b94190c9a1024af6412b84ca0d3425986d3000233c4002812b058a0ad41938796856b0d2c002865f19ae33246638ccb0d0e1e8c676928519a64f8415a86c519c504ae18d8001096609941a5860b084e10b46648ccb215a0edc54d890908e218fc41b8239031e04aa1dbc001096609941a5831b0c16109c6648ccb215a0edca098a9a86370004259826506960d342e686d3000a1ed418d82c516421b9c58f861b1992311c6638ccb009a1a1c1db961322e11b9e00084b304ca0d2c369800506360b14082834d0c16109c6648ccb076e4ba46768a9b096a090c2da85ea8c1f186c31b87f0863701740388105000212cc132834b069a001420f86030f6a10b40a3923306e60c6c6638ccb045e325c1a38bbd14c22eac31187a92bdd0c6e002842d083e0dcc30187b5198e332c1178c97068e2ef457b8a6112d20c6c2458b40885f016477b4265885e00041a687870002183c2178cf109660d3437382650ede4934b39476f800a10b420f8373041232bc4f88c4703b2325a373c005085a107c1b9911b0da61edc3da874d0ee22d943e7460f885e33c400084b3069a446c36980050f6e107c3da842d0dce183c1ba8fc30e9a1dbc3e7c69d237600146698cc7188e333c66b8ce100423282373c061054e48fa307c00109661ed43b995b6885f10bc678800109660d3488d86d30c1e1d34157460f884e10b403082a7020e07f493b8cbb1a8510be678800109660d3488d86d3085e184c216860f06061d343e78061054e543491f8787018a1b9c6a147cf855e1b4c00291bb06262c6a3c3c005083e10b403082a7247e0dcc5db8ccb198e0d1c64b46e7a4ee00dc0464107820e0ee413b468f8042012c044434b800a1a3c1a58cf48d1f0014148828b19e50e3695b85c2869b12cc0008cd90f5a332a1a5c291050e340a17ac1eb2b010996002826519ea33fc1a58c9884cb45941a4834d193904ae1da8f9c8247017c05883290159037602693ea800333c43a6800080a70c0c095400199e2001425980010d0e1a0417a4001800233c45af80dd0966048c0298cc9009a0dfc0028265071a233c46688d1226245743ff84910dce1a3c68046e7809a001493d87930b2e460467c868f8042093c8978088871b1ac436c426596be12cc00081230f02014a091c005051a0a4c6794053800212cc06e8cf116be1cdc002812319fa3444358804d00a5048e00084b301ba33c400286ad04ca01341348123108a) (ReplayFast.packedGroup 6 0x49dc0588c131f2a3a4477480471ca24ea405c8430876f0944795824d06da3e1c03a8dc9006e0af412e407589920db47c3828704c2093402684dd09de3d9c7b98075001e003401e93bb1ca20e8441d884504ce0bcc77c8d1e874309348cc93cd1f1901d69e28f8d00ea0b6c72882698a92487203ad3c51f1a0db47c382871d8600ac1308075107620fc42288d904ce1ce47c88d1f20321d7c2958671094d0946903825084bb132410380b11976018c7b984d51ecd094602182b10d4e096c126836d1f0e0944146826884a3010c35382b104b633ac12e8ef1091a396472891131f2a09341b68f871d860944134cdc90a1e0c8c8fa42518d060944469807284a3075c0ec840507423ba2126c36d1f0e3dfc3e18f4d112e0db47c383b71ece1f0c7a68c191efe09446e48ec3003e33a434382931af63ce4026855f049a1fec3fc818f22622114105824f04d20d0c1bf840109223e626bdc36d1f0e09446e482930d0e0edc7b387c31e9a30647618f7f03ce13c400f9269054a3ba410589c51de6012c27983031acf1e1c7ee4c198d621ab479c8f9100de2dfe15290ea8f870db43e18f86876f3dfc1b68f87224a0db47c38ec31efe09446e483b7112f3cac021911312850ede1e0804f0d5e12b40f384f1003e33a4343829301121fec3fc8f9922624574248824f27961bac1a18499049a3ce415283a507fd09467bf836d1f0e3b0c01b8c191e561a1c6b383b71ece1abc3d68f4d1f320af46bd84911126225c44d8815226247144278e5704a23ba40fd925f080a3ce41bf828723fd0946015815900b207742ce924b16fe0dfc05b840507fe02941a1825102e60b54064822301f2394272bcf7f06da3e1c3d38f950d4645826bdc36d1f0e1abc01b86eb1dd23a6472b850b028e21267b98ca71d210ede7bf8c19076e3caa363d11b1e710ede1b68f87006e13e403187ad1e9a0af405783b7025e051c0a6911b0d8e3a447288f3910923e426b3c03706da3e1c26484d909d63d9c7b9806302a644bc0574c1986da3e1c7bf9125016a250e3d38f94923b3f4c3e748a389ea1f0a3afc4f306f91cbe26e8d7a8cdf446c7b3450da9b21bfa1a6ceef1f210c1e26b834c82673a449238f670a221ccc7c88f7309a6485c44a88df060e39440998d671302347c030875e860f3e441d1950d1f1a347c1834085809202143fc915d20463bbc79c91f71f2112ce748804900e201bc3a58f6709321e1c26d9238895f01c47bf8e912cba394409884af0b8e126448e874b02a912be27b911086db1d247cc43478e963dca04bc2d71b920a1404b84d7025e051406e93d11ca21fec7c891310e5e46647c642d985ae372414280210d32003403280691dd23d9c9eb91fb1efd025e10c8f8705ae37241428097057e3d3416c84c909ae13b47b38f7f227e496443785b30b2e3e4476191c91dd10b6610c8f8705ae372404b82bf1e9a0b641428021009a02243fd87f9226245747d88f95068e3b0c7e184f706d90d1e10c8f87012e0afc7a682d71b920084026828505b202243fd9131068e093c346873f1f190db68118f6685b307ac0f28f7f10de3b0a04bc2191f0e0b5c6e4828500420db42868f7f05b2013404b87f90f32022487a8e50812f08647c382d71b920db427b8f6705b2025a1b6c2191f0e0b5c6e4828505b21a644a181371ca200f425442fda7523e5216cc69909ae13b47b38f1b1efd0b5e02e81470582306210cc4af1ca200f40a282191b92017416b84c909d602bc7bf82bd23ba15ac7a642d780ba051401e82870d621a1c36c88cf119a44c442288a31ece13e405780ad057a3d348a98ec906d908662578e51028a02ec10c8f8d050e1a1c0828ce9004213bc9e1866f119e23341799131108a01d412782d905ae0bf49f08f6700d24652257c10519d212bc6e4804d09de04dc86784b2895f12bc1438f6700b61a1c77b8f910e6e3e62763c2bd1e9a1eb47bf8701a3ba15ae3d48f94895f00dc14393d509f23e4438093131f190db676181f51dd10d6e14084af0ad63e549d692b306da0d6c7a69553113b0a546e4456b8d5a1a143b28872895f490c9538f9506ca1ea47a644978a5e1ab42708685092e1b94442888922ba237446c889d095e1c9c37f856b08de186c6a44113a57e3e447a682a705223cac01a853f1f1a1f0c28785131eb63dcc29787a91f2a490c763836d06b63b0caa9802d05aa044c88090188f871eb47bf43639efe33ac67687ad0f4e3e647a68f95016a3cac1438f39228a3c943e183630ee54516369874d0a2945063a68f98a25f0af4892c7ad1e99448654d8ec2a1eb079c0f08ec315363ba2879c00d0981239e30d876911ce43ba873c45b2c2d43961fa879293e3090411f85fd13e1179e30a8fd30caa179a0e8c011001a0742380c5330d1a4664a31870098a3164c87f8c50a1c70f6c6584ecf887621dc43c90a7104e42540ee82249be33b3c0ec8df0a1ab1c4c2be9660a19b119ca4d431b800a0c6a862c63726490d2e002834a893b00b424e48e389b6238a854c2952c5d4066340839c9123138444842a3800a0a8a3f2c0330fc931563228c548e5b0aac3964ca789aa329a11bc63f046d1b162a186c49ff753fca41485d809a21727fac91128f13f2ea2d94e09f934dd4a214fc788a6583a7e2c447287d3bc60028ef09f8303449c14ef5800a3bd26e7c0051b9d))) (q (q (ReplayFast.packedGroup 6 0x10c24f824d1ee60944795819304ba019c0358f4d1d221e1c7748ca722d64fb2128c0dd1e72058c7b386af052600841838e9100ce064a126c0750992010c28385490a8e3dfc7288f8d049a3cac149922703ae078417e8ee8849b15142a480750a0e127c06e8f3900e2010c020819304ba0054035821111d2061206ec075049a127c133804301ba0a7479540dd81ba1ffc468828d0d6201d426486b4849b0a3403a804326da3e543d38f7f09ea141c9068f671ee6093479540dd809a0a3403a84c900e2010c14f8f2b0042037404481d70562141c7bf81e11dd2094417ec15f008215242a288e902050ac67b982190f0d0a7e13380430d4e0a761588cb884cf0a3403a84c900863d3435c8f2b053a099c72882e726d215aa14ec0430ff2211445887a91dd23e540af936d26d2427c6594267803a013426487992782099a0b1c06f02c5099e7b985071efd097614f8cb88327010c0208ceb03260a541498f4d1dea3caa0c9c1631ece1abc03a81931f220c148758b7f053a3d3479587ad00423dfc2838f73060e3a448f7812f026e4654728419382c63d9c357807100ea13243698043008233ac0c98f7f0a3a1eb47a682a51dea3cac12e8e5104ce3ba40f086eb22d61a3a133c0430082057c9a183a504ee0bcca4385c91d2109760c98f7f00861524128d36d1285064e02780750a0e3dcc77b8fad0d0239447f58f8c82c701d4264804319d613d42798f7f1ee6058c7c886ad06363cac14980210d6a23443ff86bb1d220c0c77982a51e9a07ac33680731dd22a6c728416382c62dfc7a64163914601d60218fc31f2a1ea41288f4d032601d41528f3880eb3d340218fc31f2a0d340c982bd1b920134358825d00ea010c0208ceb19da081489593131f1a0bf413385490a7615140b1815f1ca2179c7749199244e3d9c35b883a84bb064c0218ceb19da0af46e484f109ba13bc7bf8f671ee60814133912b02c614ec2a285e68327064c6e4825d1e720d8426e866e86c301d458e425d80863f0c7ca825d040a0d3212ec0431f863e5412e834d8f4e3dfa12ec25d03263724021804119d633b489584a90ce20d3426e84ef1ece3dcc7ea84c4869b010c02093131f1a44ac0c98dc9009a1ac403a8ceb19da271417e82670a9214ec2a281631ca2179c8cc8f6710761adc0af8ee885fb372402686b1004201d40218fc31f2a1a0c7b982191acd09760c98dc900ea010c020801504ba3d9c034913b04ce44ac0c283611ee61e1ca07962c84cf010489d912b030a0d842a485450461097600a804d0d62008403a80431f863e5434184dd138a09347b9825d1d22019477486b71076495c89d425d91ca1ce47c8424d8d6200842af419380ea010c020872d1d3248041008f391dd2011c02e806301663a447b38cbb029a3dcc72884d5194e02e401389c51126064c945407580860a041268f4d00ea3cac14982871b921cb479c40758d4e32e2021c36d1f0e010c7a6825d00ea0936148825080eb010c7a6836d1f0e15ac12e80751ece010c7a6824d06da3e1c76191dd1b92444426e855d27e63caa12ec0751ece010c7a6824d06da3e1c76184c90a1e372414a804f23c6157203ac24d09ea01d4128d1111e5504aeb458ee880eb09340218f4d06da3e1c03a87011b9101d609580431e9a0db47c382511e7201d435c4251849a13d488d412b80863d34126836d1f0e3b0c67586af0d621ab47b38f391f2213d418d915921824afc1828f2b1dd2165c6e4910f22a6012c0ec815906fe4ff2021c36d1f0e010c029c6af18323d9a021c24d06da3e1c7618ceb19da04ac79c82a504a23724029801f1e56010c35382e506363bd472c825b1ece019c0358e5105c213747488ee90d9204c40ec834c80a709340958f39054a09446e4836d1f0e1a1c14980531ca209748758f9104ce0bf427a85071ece3dcc0278ef684cf0db47c3824d054a09446e482931d86099c277881b1ee644c42a493a927a63e5217ec12b1e720a9412682511b9209748758f9106da3e1c14980531ca20e8c7c686e50d0e3b0c01586b5119e44c446193a9049e1d447ca83432b2509761b68f8705263b0c015824d00ce01bc0358e911ece3ba426e83070fe23dcc3fd8507226247c417e4251806e143c1038eec80a704ac79c82a5049a3b0c1288f9523ba372412e87c30fe2466c7748e9129ce014a12ec36d1f0e3b0c13384ef10363dcc89883a084a304ac79c82a5049a0db47c38ec3275220ec40c825104ce372401b825c84cf132415284dd1ece49a488190c1276a3ba2128cec32752210c3ff812b1e7210c46e487f100e63e6477481d70922497a095c36d1f0e3b0c1288f2b050e0edc2188dc9009a1d7c007800d007a39440958f95275220ec42188450ffe099c06e919b05e604bc0938e9082571d7c01e8e5104a23cac1b68f87050e0edc2188dc9009a09347618ceb19da1f0c3cc87f11ee604ac77447c386da3e1c34388d28ebf0944795836d1f0e0a1c1db84311b920134761802b049a33a43af8e510f863e5435184a909ea141c7b38f731f5a0c1c42e87988f870db47c382870d0e1f0c761475f84a23cac1b68f87050e0edc2188dc90d0e3b0c3af8f950f874ea489888cf0db11d7e1b68f87050e3b0c015824d0d4612ac254854909ea3dcc7b3855f84320c1c74844319d8600ac12680370a1e477415e928d040e) (ReplayFast.packedGroup 6 0x4a5477441139566090a06bc04b098e16cc774405b80b2010c7ad836d1f0e1a140328f8d22823dcc297805b0db2162c467405b86da3e1c35886ad00b63ce2032c7431f3101660328f8d01ae01646e440d782263ce4140836d1f0e33ac676829505263d340998f2a80b301947c681131e72025c140836d1f0e010c7ad806101ae3cac1488f4d06c6140c28982071ece3dcc4628e511f5e16944428e9122ba0c0c8f58b2100b23ba206bc06501ad044e1b68f87051a0a1c6e4853f1e550196140809700863d6c1b68f870d0a019479c828d050e0a2c6e48f2b1e9a0d8c01a82070a06144c45e8f671ee63a442978ca70b4a224c728910505ce46e424e83651d85019604b80431eb60db47c380651e560a4c6e48363257e140c2898f911ece125c7b94065812e044c14080431eb60db47c3868519d601948758f910dca3bd401d8e51093614dc444888d11b20e7437f82d506b5044e1b68f871e9a044c44e406585020db47c380431eb633ac6768013001a019c030806f1d2237247b382951e9a0b940ae82e705c23944364806509350576172825704b60d543388673223a09e4169839882671a84174934504b2003c006835f06aa23d488e867705a60e6413b410f80863d6c1b68f870c1600e49568ec2816f0db47c386b10d8d025e04b8dc900863d6c1b68f87016e037688291da816f025c6e4836d1f0e010c7ad8893016e0a3436a8f3922364fc47b340d9809a012c79c92691dd102de05b8f9880a70db40298f86816f233c0218f5b06da3e1c34286d90d5a1cdc7c840b58cbe3e6204bc0971e720a9c58d80b51ece025c79c836d1f0e010c7ad828101b23cac1488f4d2a1a394406e8f7f040e4a3465d80b681bb025c79c836d1f0e036479582911e9a1cb476192bf1f2202d47b386af00863d6c441888522ba1bac90b8ee91d2207ec89c40d9816a3d9c04b8f39054200d40218f5b2a1a231c0a98e51016f3a442d28f72816b1b1c04bc36d1f0e025c7958035016e0a041458f4d016a3e5406c8f6700c602c4103834c81b3010c7ad80971e560db47c380b70a7e3e3406c8e51093622148ae8281006a0a2c7a68e991dd21ac43758f7f23ea4a340a9884881b3025c795836d1f0e02dc1458f4d016a3e54609834c816f025c79580b701af14fc7c640b7812e3cac1b68f870d62010c7ad86850db2233c882849b1ca202dc7b382b3029a3e8205bc0431eb60db495c8f86812f0db47c386b100863d6c1438097119e45ba04bc0431eb64414a03408583fa312203ac8d122dd01963f78f9080b74afc7c840558cda0a3c41e404380ca372402a8f870086488c79c4043808601547c3886f1efe01946e48511010a3d9c130805b0d7a01d49168ee909320b5c39981331a3e32ec10084b71e9a226c1c2826a80eb01547c380650582372202ac0851ece01946e4804300ea132404b8f2b016e035c44a880701b23a4402a815d00be07d43f28795025e394405c810f046a467c88b859706fe037479c8287033503760428f670d5e01d426480d91d2201946e480b7008605743f2812f0a163dcc02f80971e5607d43ca8e51017248a417980550d0e4afc59080dc82bb01946e480750a163dcc0428f6701b23a442878f7f0b8e12640b18f3902ba04bc0528a1f0bb210b20b1c08500ca372403a850f1efe126477480d71136213c05b80971e5613247b38043050e22c40cd87a71e9a0dfc7ca820106d2100a0aec0851ece03647488055012e3cac0328dc900ea142c7b986870086010466292bf040203767c881131ded036604b8f2b010a3d9c0328dc900ea142c7b980b70d0e010c020805d0432051c79c80ab0fca4afc1008ee91f22044c21740d7816e01946e480750a163dcc2878f7f099202147b386af00861bac6538ee91d22051c3f240b780ca3b1c6e4409780ea01946e48043012e3e549b6936906e2490c84f80a9030d025e03a80651b92143c1a6408580ca372492384f900ea3e1a032c0dd1f0e021477480651ece01b489a4065808603747c380651e560ae47a68ceb0082021477482a31e720a24026886f1efe07ac0b48ce909b6025c7488a9b215e394405b801d00e61f9c17a926b0ff61fe42cc8803108a47fc1c1838102ba444490685090a563dcc09b80d701b211141638414812f019479580dd1f0e33ac0218041010a3ba41518f390d7a0ae47a682892cba1d2c7288f73003a0c1a042c04301ba3e1c4378f7f00ca3cac15c8f4d03d601c4675818f042202147b388e11e720d2c03384ae810b010c06e8f8710de019479582b91efe3d3427b8fc30f563e52032c0dd1f0e01947b384f71f7e3ce404282d9224d021674880dd1f0e0d1c02180dd1f0e01947b38fbf1e720a14010886f1efe13b478e87331f210196010804301ba3e1c4378f7f00e2136c0328285051e3ce47a6921f00ee3a443a58ee90f0e0784259808480cb010c06e8f8710de3dfc26d804f095a00840328ee909320784258808880cb019479c804301ba3e1c4378f7f09b60084038807700d63d340f581631f2a3f0c284921f1d221e1c0424065808603747c38699008201947b9850909510196010804301ba3e1c4378f7f27ae1af477483071d22019404b41638d2200849db8349051e493a06ec04300ea03749b68f9502c6141c1a6416381ba3dcc128920d1e55037606e8f3902c63d9c03a84c900e2)) (q (ReplayFast.packedGroup 6 0x1ebe38b80f7262d1e7e90e912b22f91e6622986c68f1f186c21e96208f0f521caa6472d8c6e1cb23afc5e90ea33e043a68f6a8e670f34a30472d88ca0442380ccbf1ad912462488f188dd723fca098779214e555c0c783bb04e652cc19d860a8dcf04242ec93768db3176430d858a8dab190c1d791b10bd51b2623d8caf048606aca4346c78c5249cc117803905af11e416b80bb23510dd63178c8e84a71144129833706e91af6312857928350d361f3834c8d77101c1dd46b7900221e415146b590ee22cc47884851a061eac6aa46b182523a4a1c5c471042e429c47f838b10390d4e21e92cd2142552a1a7d5570d624f9a14bc24b052e1e6c1a99545069d1ac63b480512ad6434ca5288fb02b205c440481a728164ad440d46af88e60fb469946a789424e62350c6a309451a7e3ce90bc8d2b1184a60468f8f3a1ef22aec4750c8a15743ae42478c8a4e941234685a1960d42341d65b1b9919be21b954a8ae7152424d456b88b615cc9be856b191119b60dc90f10c17038c07980188bcf359487845ad8d2e1a54873449d990e03b4316959d02ee12722d2c0bb041652e401880188b4705fc19c93471aca06e4047820a84a309449c9817d02ee13da2ccc45725f909460da9391272609442108417023208bcadd8d648a9b191427b82410a9a2a5a2c5ccab0c990ac62be82b08ae701047e1931321cd15ae7f590e68abf19143ae847521e24d742aeca9b0485153606d93a48a8f4bec99745458b2206fc0bd92c28a7f16b42d982428a2710f4aa54509835a06dc6b2450789ee27c224ec231082e13dc11f8a970362127495044f7823213da27dd395096e13de08a801889e711eca43823e896f04649c744b38c3635e487744b18ec64362257c4290189127630480d88937116c31786e7191201049b684ab0d3e439a1cac2630729125e2bc866688630e3c8e3442f8c4a15e4331442d807a42e220ac41724e50f562e186cb06f90ede22b909d01c208bc0788c80875f189c1d743b3894a128c0068e9e875f1f5c332415d86fe05721d5c79300850e8e25193750d461f121d0d0f309490e163148457213a2a6c117415d8f2605721c1c6430c52199a1c0c3e71a450dde2bf805286db0f9c21e93ae86c718a433143618c4a15ca1afc3c104250d6e21e94cf0f3e4eba0f9c07b07ba07ca0f7c3e703de4a7c3d74355a90e091a1a6c5d92c3d0d2e3288811273d0d2619b931906f60fbc928434788ca0b1c21c87ea868b408471882891fe50c6e19b8376860f0a7487f8e7a85fb119c99d42f58c3e319a174c5f30be21dfc2d142e5879e0f541e489ee85c33cf47a284cf1e7d03666b28be1018902de05b80d885b305dc6b242d78c86070c12141238d7a048c34742d38c364b8499042b985b60a6a158c0ed08b618bc389952b21aa4c5c2ad93810c1a4de427a85ca8547119421e96510c3612143d287ab25ba589a150c6370c9d0a7e10d8d6f0c290a7630c8c66827b0344163813d1f890a4622d95fa84f310e4b10426b83a23a62133c14d04cb0b3c062425d88ae08c212dc14710b1050e0a194f680af015c902425784960d3a128c22b045a105c2fe8242849b18acac342198afe19a20cdc4372c41064e440944c82c718a49ab415d8f06010a099c6430257189c2c291ae822317648a5410f9f4a043c7f782851c55043e14982871bc90376229940e81b3343c72140d7a07a341c83b84e91c4102de6848d0f102d02d66ec8fe11f7a0a146fc40978e9233d2044c76929b5021e3bf804280eb18a48c3874d160d01ce32093570bbe1d3433240658c3630ea02dc54d272e2daa02cd1030765014e2ee91c2809f1dfc98285d525ad01361d783ab0865012602880b90221010e0218f5b06da3e1c02484c9099e13842748f671ee63724026911b04ca3b7a026c36d1f0e010c7ad804909d237242708f73099e3d9c02682651e5501360268f4d009213240218f5b06da3e1c2708f73099e3d9c05b84e91b92018c2728f7f2236054c79c92331d86454c41d88451d9204aa026c36d1f0e010c7ad804909d237242708f7309ca3dfc2648d768093010c7ad836d1f0e016c6e480491ee601343fd91052a3601947c6404d86da010c02d80970092147c28c8f731eb6372401180591f0e1aec7488069009e013479c86cf01ad013e1b6804300b601246e4804f1e9a3d6c7c390a91dd2008c02c8f730d763a44044879903ca4484728404f86da025c021805b009214647b98f5b1b92008c02c8f8700a6036402788cf11a244143ff93fb2a3643a4043852b1f1a39440878786809f0db402180531eb601648b78f8680930db47c3805b1b92010c7ad802300923d9c027805900e602240eb86af012e146c34286d9119a45749e58597016a17a2039c36d1f0e01247b3804300b63d6c6e4878f0ff1012604b836d1f0e13ec7bf804918324492024c0431eb6016c6e4836d1f0e012406e88468093025c27d8f7f06da3e1c02c805b1b921e9c7ca80491d22052c03480750266394403981d703d607840f38f4d1dd23b0c1b4926902be3ce41a282f3024e003c0c4413380b637241b68f871fa2460c65a8f3880eb010c7ad805906da01d47c34049812e13ec7bf836d1f0e01640218f5b0f4e3e5402480758ffe01d2024c05b1b9201641b68f8700863d6c02488871d86466c8d18e5103ae07ac0f080391e9a) (q (ReplayFast.packedGroup 6 0x206e11a86470bde103452f939d0b0e1d1c20082e521b255ec66442358c8e1dcc11a8c67073b1f7c7cb4235803e570411a85cd0ca222d485588bf110232aa11ac7730c8e08d45ff8c670fbe421211ac01f13ea06d40eb87732b8208d416a85970c8e32bc2c3852b0e2e1f7c52986512102421478888b5117e1a24855888117f20dfc003881b11ae0e74b0a4cc58c6e58a2657c01f0c8e1f7c529907093eb191c2f7939d13e90f560da864507aa470252fd39d195d294e2eb8465177257040448c1e881b4e7420082e51e9d0bee6a88e831d961de42328a530f02588452f840d2a3a0bec1dd4a61abd657fc2eb819bac42066c21d8a6099574e745fc49f58ee610041728cc51e9617644fa8769144d2fe66558a8f1a7e2fe263ec4612b351ba63748d0f099e31f2687cf6309d236f2374cf511eae13746dd4029805213943744d09806e01041054d078082062a676c92d123605bc4b74ceb88c6566a674c6710955332e8ba8f4a998b10041728f42997f0be479a4cbb88ae08ba65cc6392b9132d60848b92989306e40d78c48995f0b942008f408e171c2c653d19d21cd0b9665782e5194d32be1728cae996707240e08018995f0f9c1ed89ec995743bc21e954b1749329e4fc83e11741319e8d58bb098932314878401f803e262a60cc1a912d9304e2ff8ea297d717bc7c04be18bb2246a214c42928812f6619b83be9707186c4c94b7f88ca34a2418c83106890bc638e90d922460bc22abc5572822156a1acc3370f1a0b32002c00506b111ae232846f08d52d560708b5486ab11ec1aa4b5581e24e9258ec60101891d862c78760913f005c2c8889e95f306ec6a64ab388ca566c9908ba293e322fc440959a91f706e447d48c581c223124e2c1b90b86018c10545a5886e3504327401f8c8e532c00f909f0b4a301c4f889c5213e086c14e88b3117e429c440946513ee4e8463b89e5219227f24fbc5d9143927c64f8909f138927c684f821b053a22cc45a88bf214e23fc855888128ca504c0d4835b0f022df45e58ba3059211dc188833b1e4d169600f909f0c8e16949b090c30fbe17fc2fe8c072b7a191c14e88b3116a22fc47f943b21562204a0985e106b6161c60e85691ee9271630c8c208b4b007c6038471213e0a7445988bf214e2204a328487061e10dc5be429d853a3082023c0632b21007e023801f213e2b1cae6802b284a22fc4408c771369011e4e2801f213e169402394fd13e2250c1a649f1a13e27c43228a2721e2031c07093a5048204144fb93851403159c50a49f7853a285a4f8c78f1287159c6104047a73a191432384011286011c3ef945513ed250e20086470f761f7ca2a89f48b4b27149ce801f0c8e250c4f893a702e616924f8c34308021f7c7a783d90786280a4a1c3430f761f7c4a149c5a73a007c84f95c7005a194445988ff102b4c845ea4047a6ba43c49d3831111ca03840b980468b4b0d0c322909f0b4a4d74878831111ca0384023c1bf008d1696ade8c21086e159cb104413815a3b6c02e82408347108ca7f918482e7191423d90ad048606fca434047824e0902016c567180100ae30c8ad4803f104c44181d7213e088c32385970b4a2aec9b0817f06724d1c3ef8ec501c2006402381b91dd605640d1881b102a05cc00f802b005a372c7968f5d012a44ca44bc5e12969169684f8ac9035221fc43a829d15a9104e9c9939d138a104c2d28bcb112e220c9ae90f102ee038418f801907fe2be49a4805d05ce31a22d2d09f26c256f42d24413a73a427c1a18413035221dc43f88ff10ea4c8414e8be88827225c18f8412938b18dc9ce86470f76186c3ef89c50b4a2ebc1a98ba48b4b4e4422e9393036a191444185a4938b1eec1a189438ed2565a2d2c545218605fc9a385ff01c2169400c85cd00d254cca0c48fb835e006247ac4bb0a2d1c6e2f0801915ee4d92209c71b27264e749a486450c8e104c3ef90f10e920b9c8c1805d1b9a2c42209c41311e91c6e9c8842111064e4c0da8457273a191438d48f58ee62f5c5d891ab20491c6e1ff854526c2430c0bf93470bfe038400c80690b9654f4173837a8827087431790f12662498c362871b25c90bf697f841305f912461ef824b0921239600a800d031123869908a0082c3005c0b091d891bf3f347b548d9866e09d472f454b8a9619a2469c7210ef209cc86f48d184c20a5a41ac83528c923367e68cb6918f186461348c581e20062461c275227922f60d3800ba38a002a458c78117b11c26384941291471e04584489d8c6e347244dc6890fe10bd6a8490ff05e9225e23d82c908ae220c08984f3290e4a84a8590ac822706ac0bb8112912b00dc10948938bc60d82446c7690ee63aa2444c7dd1d51221e20b9498910b12842ac488388ae56a2439c7530e4a1c8c3f8c7f107391fb63f6887290bb186c32790fd265d1a7e237861b02121a7ca32484f8f022d52418c2951bd11a7e974883126ee42ac34f48498f022e0a41fc78117d520f6a8c95088fef18e43fb9464902f05fc10646b182121ac2408c63f08c6187c21e8c3b29b6121c37c86f510ee23fc45590b10d6620263a98802900f1b9435987530df2200e39388df10c11fee1e68cca8ff31edc8a143b78c520eda3f8c8d910c11fbea9094ba8fd704140c792bc8fcf115c36340b7816e34223e1c1e11dd504ee9f38ddd0275) (ReplayFast.packedGroup 6 0x34aa016c02d12f52ace0208d0e902f4614559426b83f609aa336c61d1d9d00161b5800488a30fe440b442988a210a20d7c1af0cd905762cb815c80ab008402a472f85261cba590cd671859050e02e814288cf0aac590439188ce0e4211cc463047131ae31b8c6a988711146214c41825e31023e6c21b1fe9116622c87150f9935ee21d91b69a0b11842318ab0989f18e4627440d8c361032032c61b00c9007e00f8c2092ff18e42ec83e7189d019621e8cb0803f186400f856700ca301c4bf8d670c6e24e448c895508c634a24bfc97f1a0934a621c81109a0b301c0328619136a0c8c4eb843913ee46da35bcd050221103621e811080cb0194610429f8c3a10ec6584065853e007c2b38c07081a359c4b0898f00ca2552206c29f0c8e1adc3ef840c8d6f0a7c00f8c070d6e34bc1b38a8a8d6f288c35b899e853f0a7c4bfcc070c3217646989424853f007c2b38c0713ca246414f83231cad254e2b3897f12a6111c37e8f9c8f9311549d187c89a0b10e459c401f803e0d34682401f803e2792682cb87003f007c1a68c0697bb359c5ee419386462d6200fcb99140e064c00f89b4863b22fc4408c7c803f18e432788bf11023a0c4eb86390c9e22fc440801f29620c744e3436d86da2fca032c46100c92f767218978929f18e4ae9864f1166429c4a788b5215628348a8895f97ba4cbc5a6494f940a45445e945f7929e397c4af453990ba4cbc37e85f70a7128365028a0d10ba27525aed5d3180a29e45ae86371a092e6630c8a16963b187432888b3116a23fc4138b1d27422f4a58ed32113c758d453441939af62c740c98b991722278c2328dc89733118450a8dc91849064e6bd8b1d032634a459c8b991cbf18dc42e4d298c32397c69482a09cbf09e45b84d29a86222fa032c6fd00c9064e58e8d7b0326007c232939d0a9a186450e8c310c6e193c45f88811a5231cc5d14193832627942328dc91731064e23081930c32397a0c9c1931516372621e85d907ce593a6bdcb1d1af62c7473d8dc91d22186474c834d16393a6613c89ce9d23186473d8dc9163a18dc32788bf11023a0c1a689d69d071184a9c429f8c8e0a7a73dcb1d1cf62e3453f8a150327118430e81929cf7186458e834d1cbd064e31b843b0c9e064c45f4e5f9d96267a72bc99f198e275a728c4392a95390e4bf885d12a510362a6840c949329e48a78a489b934c0400f4b1d98024e7430c8dc891e718dc997854726ce23c43d2955e8f2f0f3c99090a10d8b10e4479429f8f2e0a7a2a3c43d0a8d153632285450a9a039406d84f7274a09022a6c6450a8a08ac28393a509ee2c72115c453030608aa14fc6450f6a4cc431790f1274e1b1414f854c8f2f191410d87df0f2e18bc878935d274e15340bd829f113e1b146534de9913a2afa6eeca69113b176444e4d778f0227e250dd32113a51e3e50d82790f1e35da6ecc9752bd226126e4cbd52b8e4e826bdc34d142935e613c8b510f02331250dc61b0c32286a6bbc34d13b9286e1a68a1a9adf261437e8954963b42b42118b1d152d35b6a498c8884bf097c01f803b1911359e190801e9aab405c83d4ca588e632926a8c4a10a31347668e85c69a834c844fe4d1f84ea347a69cc5fd23cd34ce33a90ec97034e845c04b1b8ad22c6a68fc78d077534762c7879085970b2c0624d0fa4563f0c3e64cafa2364adc1dd4cab82122e62145c01700224c441234283aa220a0c14594e885073c8c1418f36906300dc8c64345868a20c46fc828d1fc130660ef8d9c818711d4322821d0486522406185ae83a7074c6ce8db903d237025fec0fb29e92fe630d861914352b3608489b49567006446280c490e713c42728dfc84b7096c7c4401f803e301a11ac235158d1a5e28a80370a39007e00f898a87ab18dc32683e52c390d6625186a31f91007e00f869707a9007e18783d50876007c16a846510e6121c3da821d0c3a21dc43c887f11fe209c43a94bb184243643b6876b14c2509423c81c706b234e44fb4a61a6422fb2439c4650876121c2328a610a56187443c90ab10ee23fc6188b93299e17e431b87d52c4e1a244394a618876121c43c88272976308252fd39d14d5294e31595e691af159c53f401f803e262a38ec3db03371194658401f980e007c543819b0d2f1c0456b419b803e066c34b8a87178a159cabb871d104e21e4acd8461061e2e4a38ec61d2c1a164c0638c21186228742f081b50e3a18ac86c939b233a15d42ad855923be4de234bcecd07ab007c543419b833625ec0cd801f1832591c43f88751302175ca12419b803e066c1ea801f0d2e235c31c8a750c3a193c45990a728ca0c3c5c349f586fa172a46bc69703362b1a34bc01f0d2e206e3808a868d2f066c34b8d5115711a5e2eb8acc87ab15a45fe8acd0e0229ea17dc61d14ed096e2678f68846b04245c3419b833615a460b419b83362ffc32888b311fe4e7440a419ba73a08d400f881b036a0c3c0cd85cd04b650343a690d92af64e6c18781b50e2a19149c9954106fa42e42e5860d2bc9096e32888bf110222cc42d95eb05f631ba0cdc647046a066c2c3874d2819066e00f8235103606d422c871511ae54741ea95410bfe18342c787cd0eea4e6c85c869706fa579418f95eb14c2096ca2e819a91af235c5308651116622fc47f88811565235e86c862b2af64de4af2842d0ab5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcac604455fa9d62aba188c77f2c25007e2368c9e800b007c0028a14854710f423286372ca20a8c35a887911fe42ac3479626800b007c2af800507ce1d746b3831108722da2188c71110ee23fc9908be6800b00143238aa30abe1d74a658d670bee086c00f872d0c5e116c878946b2c360b3c188472d9ace2dacade872c8cdb1e14aa545f7803e29fc697855f9546007c60043578876187431c84630cda19346588d0f1bc10d3e9718bac85f3434c47890a7069d09e669d88b4818324a4971896a803f0d5c3bb801f0f1e186413c878f0eee0d5c0608d671232281c2fb80d10abe0be4511478f8eee359c1ab89d68bef18647588e4286db292c69f8b5086af0db43bb85f706ae10e430c872c8b1316242fd45f7869a0db2289c4390e590db63bb836d01820d5c2b38d67005a345c2fb43578ace0d5a1b6c6190eee359c3c780c10a26001442e855f06da248430c86370c9e22e44069401113a0c4c5804921913a25ca42ecd670c3218dc32788b521560c5c44e895e8a271ddc6b3878f000a186418b85128f1f4e7406047778182191444c80048a2737742ec8b1c86db22745a640c38ace09e2060c0c3018226d21adcd651ad90bd64ee851313a50a2e21c8ca081870304551875d0186359c002801f08e218e430c864f1e62505c65c8721020a0a2c1ad88b3214e555c0c788bf110223fc3bc82f51a1a35da1adc45b0c5e51ac16790f12c36086c3da8311891e0c4217aca1b13aa55e4a5889bc851722fc44088b5104e0a2c9d58d0d13350a2e48989970e022752061cd670c32007c23886390c9e505c50688b5117e42ac440835b1a1a2772060ca2f0182086c3ae8d670c32001445a88b9117e42ac406888101862a8c145862f08b643c4a3580bd05ea159c32394cb0c320db41a68de886db159c247836d28020c4c1a68a9886db217455342f5926a18dc49884651a510a2eadf828b0c6e159c3c78776818722fc44088b311fe429c060875d1ace1864002863922a22a8c061856708e2555c9f390b128260db40c781050e421de4abc90df05ea43c49d3935d0692586c0c442f58ace191c3ef89530ea256d475983c10e21030e3ae8aa30182186406182f4891f11dc8bf40c39ace0a4432394cb1166429c31c915111fe0014aab90b12826063c39087791242123c06149219ace35e45ea448f91fe504c858872121e2116c317946b017a0a44247436d92a234a44b942f58c8e1d7455187df299622cc853863922a222fc44088ff0182359c002955727ce42c4a09818f020a1c843bc80c306da253a061c21b2af2437c3a88453066e4472060ca2f0eba359c07f88b5104e0bd44908567018603043a68e4685eb34c43ae86471546532c45990a70c72454445a90ab104e23fc6b3800513c642c4a09955727ce11dc3908779031e041418990df05ea0bfc524802d091d2926677925b0ea1123e189874d0e9233547b687a30f363d047b8848f1b590bd66b3895314922f7417a8b5c95470c5c0024a2f8c3228b62ec942490bb2dfc551411b822e046c00c470d98624cbc5b643498f6a086c22d8477066e10cc16791730c5e09d413995e7274635b4a49870d069119b621d885d0cda4ebc41281e3176d260621e843b1465217684b843b0cda07a49d7428b85164cbcb1d482b887228b23bbcacb26ce2a9a3aec31900091d462038f4f0dcf26fc1ee87768d6355749904631842a20ac9b942978ac6159c4c0401f8ace2462002c005171a007c0028e7b052e261430d861d14fe30942af87d90d622b4a29cc779038e346a14bc005142a14e40028ad3273a0a5a29cce7b000a11b43738984852f28546a18be6800b39ec29c82d5000a159c14b85f7931e35bc2238be10c1d14e600285671cf60d5e6b3895486974e749908a6a85f3186429c428b8bb226ea09ec5d913b100160028e7b1ace0a5c30c801f0c6e193c45988b521560a2c09e885d0bb227aa09ec2971cf6359c002813d0c6e007c30c864f116622d4855828b01a24d9c4f5834b064e2bc2145c8ff26422cf459a935308e62ccc1f6833729664e74550413d8bee2592061ce530183034474d4005800a27dc3a840058b9a030c73d8d67052e04f4322801f2a3e550423a828b089a086c6b3949928be51a4b3580c10c060624219800506ba0d5cb2a87490e9a577a09ec2f90c6e04f217cc6190fee2aa49a88ada827b25549b3898e81870be473d8d6701fe0a5c00f875d273a0414aa0813d0186392472f8dd881871d7432386310186028466b413d8bb2275c511813d12310be673d8d6717d6173432888b5104e28bc17c4beb945e57343a84a2f8c3218e43fb864f116a209c52349619d1632fc7bd4297852e284400f87d9052e191c5f542f995524eac51742979b92159c00f844f0c32345c73d8d6712722f844b089190c6e255423693771bc237643268edd28320be40c788b511721de468d882710aa218c428896d148e0f843178297064e251a73dc32b003d390e4cf93ab13ad345e2b386190abe0cac6b38be11a2e291a6e4cdc91c864cc43a28dc91ee9390e721801f0c3218dc32788b9101a22d44138d67148e397c5b693730282267c193807b147d291e49593ab12a9249649280cf01a2291a492d3cf1249397e06780d11495390e6e485831ee937263ec801e942317642eb8a109a5757747c04b6b887210f45b54d0f83b6) (ReplayFast.packedGroup 6 0x1ca468f82d114a522f61f390b486b708240519552839307240e0835a91770f3c3c088a89173106466e48a9aac2348a3e4c43f0f921b1241fc865163d20d605190be902f1e4c5fd80428e67117c39947198e32294a12fc45b0c5e4cdc12f4811814a528a3edc77f25b653aa283c8630a0d1f2e08a80a30d8e0822283c8790d8903ae07584f70a0e06c440b47bf82fa08b2205d18f08161e5623295a28e070f0ca1c465387f6194a379c08f00311b5619b95508d8f05e40c080188d1f1d143ed4661959a27922fbc46f0b13344c982448d87ca120a1c8c8bb115506261c8887681a71d8c95840cf81a60c840698a21062e28543ee832b019e49f41958629089a51ac05e961b25aa1f740c489d7091a288c4f2935112311236226821b0f6a4cc49319369281210cca5e8327091a1e5439f91bb138d062693e92d500721f74239933907da06222a6c77f13b5035e3bf8a2a81a7034c18780d6871718fc10b85892875097612e83cb225909764e083d713d9035e50a8a071442034c06b831f13ce0e2c984854d20ea21dc47f8465260a30b42fb862908ae1a3c4db86c704ba10145aa8f4f257a0b9c3a49349050627222a6c54d102227aa2a6c54d1ad224622a6c91f139a04241f2957287174c2451140d78646034e51080d301ae285217ac41b059e51aa06bca0713b2035c18c838b08ca0bd4868841113490e2e23283192a764c14616862908ca0c4ca9c887910fa42ac406932f123e27347e083771425035e3eb831901ae033a17ac46521a2243206bc2f506321f5c99886410c4e0c4c73e87450cc2177424d80b30c82189c33085dd01ae283a17acc2d05d61194982890b110252c418989bc85d730b416fc4652b0a54e215ac453285e05ec6b2823081a728840698a1513ca281c15a82eb13ad0ad62fb82b50c8618a410d82df160e288c3da86d5118243c414880bf0b5e090216fc7d714450ad64eb8919136a10e415a80d114464cc4379883526650ad63eb8ce31375034e50a8a210e06034c30f82df13c2273c21e86fd08ca1efc47888fd11fe2204982954b056a4e744ef42df8f760b7c4ea843d1cae27541c589db273a153417a89d305ca27443e4c1a510ed0e2eb22815d13a21e644e942df85d6281a069c61f01a627844e78465192d034e4ec84470dfa0b1c17589b1042e11b499788f111f2429c47f838b103a215caab93e7260a0b7c0ad810d0216034c45e470394421c0c0998a228e07288450a8a230e0620fc3e589e1139e1f244cc47cb9cae281a3e4c46321a11c0e3eb86270b0a4cc43e5812b26ba43c4334849b0e061f24320817b0bd6359436d8091097a146241fc9b11352265466389aa8f971f5c2c2845b24c604ac939935d0cd2126c9cd864111ca17ac263814d1cfa1462175c61f05d50bde17b838a8f0b0f0c19883468f072f6c0d447778c425832067c0cf2ac51a3e1f283cf134e1b1c4e045f792321a544cf458b8086435c7be87a11f0911a681a906b09ce3862204d60b1202334a201c9fd079e281a1cdd0011ce214c4809434f8ee63e2a067c34f01a2033c4cb434f921a0354489417582b205d2175c461192d0ba66b48810856b28a496589e88457429450141c3845613da02dc4690f061f2a027c0050bee016c0e182b5069e231c2e8864705d6126c2f4960707ce431423289051212013c45488750da60ba497584ad09aa158428a8c1486eb20fc021434f8386001446383f300550ad60e1861b0bee30920e1c05b056a0d3c3bb81c2869f17dc0028c2d069e0bac600434f913a22cc47f868f158a53ac18b8ab085d71f641ba82ea856b0ad42fb80050eee0a8c61542b5869e17dc0028c2d0ba2227445988ff1806001439680050c8e17a47c083ed062e3d0c3a48f770efe53ac3d482b517210d3e00285f7069e227445988ff07362eb4a75831716f50e6e2fb8005069e227445988ff096653ac602831717210d3e31b8c2b178603062ec858a80b757ac02d85f7000a03043bb8a82818334bc02dd5eb0bee0e6c002805b1806001432385d10f09016e060889d116622d447f882700b629cc60294eb170a0c3c5ab9447063225e202dca81113a22d445988ff2156209c3bf930529d610241128169069e2e44186831500b626221a7d0bd0ec631d41d540c1913a22d441380c1069e29ca060c89d116623fca7588b5104e174431a832b01822a04971938d16f60c3c5a1439b800a17dc61342eb88b618bc10d87b508ea0caca0182eb2a2e0a44a3590f108064b4405e839a913b18d462e485d801e00340788d6c8f1f191c46643e187c2259a247c2cf091d17de2fb8619000a21742b3878f185921762fb86190eee2274002898d0bee001430c885d1172186418c8513167522e67418b6e913b17dc30c80050eee0c8c4c6485d90fe21d4516478f8efe33123bbc5d10efe31ba3afd4c321cd17de2fb80050ace30b42e880050ebd17de2fb897b0bee001461685d10eee191c3c2c7d9196d1dde0028c2d0eee159c2e8875f8c8e1d7a3bbc005185a186431b85d10c9a22d48558321131e4cbc4aa475d916623fca7541c3800a30b20b0c7b521e24e9c0b080db038632722afd2cf0abd058687880db26ba116c317821b08f212dc6b28fc702c21c0c65345f7863217da396c793010d1a3e2388c9e8bef186400286370bb2193445988ff065617dca758b888bef)) (q (ReplayFast.packedGroup 6 0x9542378bd516b2205458882c70a710d9e07b80eb06ce301ca1e8c2d0c3a1f2a29cc85f120d0bf6433885b07a60bf2291c61d13990d9e1b38a8708ea430c2fe949c86cf29d49b089112ba618dc23783671ace30b4aec802d0efe318a1b3c17f285e17f485d936112224d1c31b95d3005a26ac9c98c2d2bb2192c45988b511fe42ac967831192be2f4a07bc0eb01ee0c441958a07009e037453a431181ee03ac1b38c07062218dc291890d2c9a00144ce89a30c32159ca7587af18b1148e23a87d92a2d0d9e1888c07069b59340274311980e0c4450e423184622a8a188c44b009e0c441188fcd185a1dfcb09834b8c3630c2188c311185a1764545861b1a86584c29c8a6a862311bc4de889d0c362a2a118c62d25a6157411842f18c2654c207bc0f701d60b761958c0681ef03dc02780050c3a285448c8a1f0ace11bc3bf941681ef1874075863701ee59344bd95c7271a584c5ac877f164103de29580f705e22c8409e8be1058e111423786370c3a4e5c0668631104a20a462188ff10ae1f4c68082dd0d661d5c391868d0fc6235437f879d29410bc62e88a1c81ef11bc31b861d042a3b74b09864d0e461c9445a882721560bc459080f71232263c4aa84490c1e502ca8287bd0df603240b5875310e221842c68523102503de31b861d0c9a22d4855882704464e341a584490f7a1d4c07b42f18c3a0c4207bc6370c3a193445a90ab1dba1124307889b0f7903ae1788b7d05e203dc1b38599069a29940758161168a1e5c5d1434d8fea2efc1a68461179629945e3858901d62d123fac49d14c916661918461168a1e5c31b89891746173c9ce8bc686cf0bc407b859906ce013c4f9436786ce4d7c532436793e60d9c5e547cb8b9e0c422ccc2f11a5e27ca1a6c25114c903ae2cc92af110605dc30080ea85e303dc1a682f10f96116452c47cb8f96013c4f242f18f960bc438a861d10910bc6002804f0fea0bc44f447cb81ba296430e87cb0e2a212642484290b9a2e02424c7931092010a3e5c0dd0f96296a3fac5d90b9e27a23e5cd2f13cd0d361a680f68f5f17642e789a288074eac4ed439188fe0f9c201434d869a1c541c887ae8d630f3c35847af88b20c8c525879714d50e46258832307211c5623c8337272a0fc40d99215096e1f2a258c793008610363c0877f17dd0e4647c9391036a10a40c08421082e0d6c2e683c11a590d36191834d009e10341c8899f02c227f43cb89d6881b103400285cf2b72331c50c440d8c6e11844c4434d87224d7c5438d2f0c3a10349ce8fcd069a1c52206c63708c2262409e879713fd0e46191840d009e00142588a230722240c85595b2881b037420647158a9a584a206c7150c6e1184206471594a218dc230861d022228722bbc577023213dc0748884896318d450f4459a1864d1c07280db119910a647c818111f206d404c820a869b3a0c43f88751ba6509207bc0f717250bc6178942081ef2f1407b898a85e322cc47f90c4838b173c61640f7869a2c840e280f726c218d423085cf131210a446b84b105e110a64de92ea85e318d423085cf13120c7c3ed83e5147d03de1a681c508c223ac6b386470bd203dc0278a1c81ef18bc22c876d0ed6324438a885d08aa1ed410e80f70fea0c7c0bd842905e21d243a68423230a1ebc9c082cd097a147488c94e491d72c846b386351f9a2624543434d838a0d349b089dd11d5265e21c8a4a91d72a1c84d8b6c869b11844e981c5132e18bc22a87b50e2654ac3b18a1d07ce42dc1f385d9069a23ac2b0877914c211e4a28942d28ea30b42ad8545038e5474305806717b1265e4ee89d5117e22047418d0b091210ec1f3899693bb187454349d593ee50924e9c04f1732001461689cdac8626f6ac188b2838b07144c549abaa8246420e2c1c51356430c2fe90bb137a41d443b89c791fe29824ded0c30bfa42ec229934702fe11fc323949908421f7c4de8b211ace03c407082e70f264a841bd804304823bacae79253138316847b449bd88fe0cb41fd8f4f079e2fca4d5c461137a2c8431a89ab0c6a11842e78989151526f62308a51090e21e4413834b1363186c151434b96e24e5c54541c5838a0d2a4d5c61b087a26c20e2c461038a2c846b3909f009e2fe415180d71a91071623f86470fbe114c3c7832d000a1914140862d28ee08c40e280c7048204147e8805d00d227dc79d8dcb1ed259449c384d725161e5c5b8434b93560d2a206c99f081a2a2a1a5c46106962c8454585cf2ca10d2e528848710ee23fc1a589b5a60a30b21a5ca51090e21dc47f834a9363173c8a549ab887618742308637134e452c243887711fe04f49828b20934f1874232909893332944ae0914a931318746ab47f18dca1fc24bcc1b125a1023604c820101190a1e1438dd71fb60a347d3493590e624d23f4c4190fd125ce20c816692d7004400681d4850f25ac14382931bcd25ae7f882851c5921ce4b5887308d125ae26f84eb09da38024a9cf791b8a079c75f49519d763aac0f08d9c929f3864a2e84d91c1124d6b1e8e169263389483c828d1fd9248600793e48123026c0488018907f373441f491f82be45ea489d34928b20552083c107076923d608182428b07023c2c185e111e924162998e6e91f34e4c19c84f6919b4a842ff85fd04860904210811909ee52140b348c788aa54ac3b5876d0e26) (ReplayFast.packedGroup 6 0x1e3489e428d99de0a5414682931e9e3cec796830105fd045e2388de081bf0b3c08b852701be0312324d10329ba1b342e3462b8ce219cc38c45f3839a09cc02f94ec8bdf18b48d98fc68ba303dca7645a38c3a18644ce4409ac16102448088e311b5166690695f48abf135c82e42ff85fe373a11fc23f0486469498b455ba62e00f469c452180d6451a286c1db183111ce326861d14f9024604885970f1e02442cb8343003e143402783190e9a148423945458b2e1cb2290ca01123102ae78285a120a1018603080aa87230e44588450d8122165c7e686470bd214ac1a1801f05e60c5c3a487370e863ddc7bd8f790d5a1a0437287df0e4e1eec2864345868a3a5c05a44bd888a187411244738c8e17a446f43ed9636251a123c343062e007a048c343003e0c5c048422b9a3a170a0e7c2cf2469024661683ed13ee191c1a1801f000a0244322847b215a05cc9ce88a50486047c0e7822b0fbe34ac0218a23054635da0e7c0050686007c32384550e2654ac3b6876b0e520b449d181cf048e28442ba84a126fd073e2f78575039d0fb661685d90686007c002809107da4e74ae086370c9a271c45943ed8686007c322847b215a047c12188a502e61764123c00508aa54ac1a1801f0eda1dac39482d127461aac32387130e2a1eec008852b05e61d340e78f791ef61b9412386ff11aa237439342478d161a347aa91371e41073e2da85b30bde128436d85591fa21b42048c47b0a8a4deca43954d048d007e048801f00ca2e4c07581cf07da0cdc23985210ab652cc45984bc8ab716644dd452187da11cca79444b8cc22462115c61b0c3a26920e7c01f065603ac5c98065003e024422588b3039e1484678822a8a4333c44dd444ba14e23fc225855e839f165c3ec81ce80b7512c0d090a711664bacb2185f30c92016a0e7c129039e191c2f48fcd1e223a9c330890e897b18d42cb8fcd0c9a11f630d8a268897512ca3289168717339c6d8419988963292048c065003e2e4c07583f3009e593442d87ca803f2e4c032801f033203ac4db85971f9a192c51385970c8e0e2c30e86191342285c048877f2a5e246a1c5c46113990666503801f80ca2e4c075819908fa118425e801f283a429c43b94451f6a0c7c1c544bd833211f423085d10c6a330c570447d958e57dc00f41998ba2013c290846108fa427c25e8199003e17cc63f44bd8a42118417889cc88fb148423084bd0a42174431a855b05e211f22adc04f0a42165c32385e90e261744a8a83e71e851486564846d097b507441b890929d50e2e236941d214e21dc00f861b2bee3a0c5bb415ba14a27ea032cc2d00ca056c195838a889324b4447899287172e4c30c80eb15ae0cd44c542a18c320a842b3893a82b70194195815b172621840328c21122259345438c310d3e262a17bc5d716c1056e5c9806510c200140ad933505ed0db6326836d11650bde002964d13ee2774236863926ee1934459838b1446267c3578c7108920bdc4fe438b8c72193445996530d5e2fb21b6c8ff0d5e35020adc06517260014b268d6706960db44c78b9317c22554223815a86db0014b2681c9869627dcae1419d81321bca032c0651859042e0278a1880cb21846038b93021612f4032819d150e331c5b64065800a0db40e48619066a00140bf83391316168c9a385cd1aca0e2c03244bd821630821c5c08f03720f04104436da8462c8219ac5670fed07269b080048217042c616409188aa54ac31587130afa244464580ed0bd205ec2ad93810a4e14940488d6d14a612f436d851c82b70b1c2368639042e19346f093a128323b7430788b30efa1dec39186fb103a21c40ad833480cb18e423680651962056621c8b708217301c4308b9301d607240ce86b512220db41bf8a5108da18e4ae0838b0a422a1c11d90952a4a042c0868225044e0564925802500151d4e084898e8d6b2214191881486db075cae08a5108da18e4290823b212a2a1c1b68879104e05d4618452194a211b431c90a710ee3a0c35a8b76871711b431c8998839318ac0e490c313ba226c0ce85cd13ba18ac38988830afa2a1c21d9525044e031c2ad93170a4214941c58a5310ee1d4c1b6ce8306d9226eae1898b064618e432688bf11023a0c6bd8a4a839322140e4832313ba27dc31c864d117e22047418b6c910b359c441c6391316330421c8b6c90c303ac56b485f8c361874519447d88c2452c4c4882a85e3187451841c984361154a95862b0e2615f486a832301da322c7e193170ab60d7430685270a4a0bc46b68a5308fa12ec3c681c90b95217602789b890b7186c5704857809e282a424c64b15152056236863913ee205443f88751053340c6184815aa7212241f389d6902710e466047f5866e114c0bf93470a120d6a3f1cb210f5f3ee4b21419d86462c820bac05102ea0892024c639214e50a484a823b24ce30e40ce80488f2f20943d295268eaf187452d475387e206ec3c683bb0d9e171a024c02500911cee30c89cc8e2b115415b464b8c36349a318c23512b903ae0758b928c270ca41ff40eb81d62f122ccc5cf0efe1cea2c6d19711ca53e22aed5412cbd14e6a7892d086cf02d494d834484ab2a1c9c68b6c81ef3a5c63440eb81d603dc1b3832b04a911663bf88b084ab1c5412a846f08b229d430e89cd1811095647c939106464e4c2108417020a))) (q (q (ReplayFast.packedGroup 6 0xb49b080070782118c0ac85cd02f2255c21c8485047221e40c78827041605a484b892c82f300ac0169361103602420acc63908c60a7c5434091805600b49b0800707f20f0408882f1022d00b6015800707e20fe41e08111012217340bc817f218624441058617031e08840ac8bd7005a20ba0acc639047210f40ac422195aa2b845648aab082224ea0bcc179012200ac00383f90782301c31c85cd14a2578c11c8879031e209c1058169212e2a1a0bcc02b000e0fe41e0811110be045e5188ac9155625a449d409181ee00ac00383f90782024207bc11115ad02461a58c4f180d015621c8aec800f04440158647000e0844109817903022c9c07b80910f6a115401080550372174413e86710d8651fc8dd40f7964e00ac0038213030208447c08dcb1e9e0d1407b8295051d042e881827d0d86147207bc1bb0389024618b87de80430cdca8780210d8d01560ea82d100d603da003c5cd022200ac18b800700aa4d84085818f01221c547a795eb022e3e8a048c02b0222173418b800700aa4d8422a84b10bc202443a4824705fe18dc239410b805604442e68317000e01549b0820902d2060414687151b963d3caf58fa30c72193445a88bf104e2204110810b097a09d2146c02b041204442e68317000e01549b084550962178404887492376091c1b882ff2a560a5a06bd5f90dc5024604883ed2a561d8c06b40558056191c3ef8dcb1e9e3e8c02a8209031e0a3414482951e760a3e2908f88851b3ed408b40558c7200ac0c0817f2b82193445f888100aa088614a828f1f123a5c79640559626343408540078c8e0c5ca6582f30056075c23b83372a1e001c22a80210d8e082418d819f2a6a550c0dd876b1cb6006c2f284c900aa33bc6e58f4f223a51bc79d86ab11dd01563a4874d0a320ab4932913c8043088424740078c8e1f7c7a78dcb299600ac36a85cd05e6570400381bb0c6e1794264802116260a24146828f1e763e247968303060a474ca368e931f263da42e48e52804311944cc40079e9e372c677837f0b9a0d0c01581d70c8e082477582a3086a0dbc1b58f971e5a1a44010828f00aa093c264883b1082179440c886d0b2e001c8db83ea85ff22cc45f88ff11024c845608b4f1a1a2f42168d1bb29da01ac0ea827d00223a72151c337075a3532133cc9d1132182408e809904ce4a8214bc6512bfe0a5c4c2427594720f3c51d411188f600ac0888337036634f41f8950f234209d49c890bb272a181c08f86c70412059c279803524060de2139c36f252d091e8dd94ed1cb6440c374420f8bc2027c107413d948e261a088c47b00564e44258409187da194445a88bf104e220408580911289042e5728ae31a7e28d206bc0d713062a1c5ff861d134e33143c08ae281af194445f8881116a209c45988ff01ae0244990893e81234e5c04840d795ca1ac45714091947228ec7288a34805700ac1a1830f003d00ae088804f0686007c1798091000a3f3406b8247141204f431b8b9908ca00ac085834902b73b74a0c93772afe3782085c00502161864326941911661dfc47f88e08057001442e802b139904f60888091060104460ad82472b8e044409e827308fa0a8c513427394223f3404895cd0b9a0d0c00f84552c9a54ac31595c70ed61ca4231843905a24e8c25c8c6b28f5035e23e89b70c6e193445a847121563b74a0c86b301ae1534223860f0f7a1bdc344880882b704440ad847d01220d0c00f89b70c72193445990a711fe555c9f39413031e04143bc827314120bfc434954d292607bc23e93a113fd0bfe31c8471133109ce088815b012226dc23e863906d9056e0888343003e191c22a964d2a561c54315876b0e520b449d182ff0bd228240ad886906d20dc46168f431e4217bc2a28ccf04e6017c036874d0e923cd46e08f7707121ae20adc15b144a118c29189a085ff1154a958343003e1dac315872905a24e8c088835d10d20da417f84552a561d8c28986b113fd0bfe23b834905fd144eb268a0686bb1154a958343003e1dac315872905a24e8cb268111140e056c1ae831912350d76380899e82b702441a1801f132a0bc49d08c6f1a5a26bc3bc83c108ee230a088c5d90222091cb288c068223044486e83f30c720d0c00f815b07ce0d74229886902d220cc0c7897f0a2611dc2d18b772a560da44638b728b470cdc1f38439275e21dca5995670695144e86e8bec86bb04441ab8a8682b704441238343003e056c10d845310d20d74afb8bd7181e1ed4a95862b069211dc19b876b06d20bfca37435d90d205ec9bd84710686007c6f093772832063c08287792a9a00645ea81ef88ee09cc5ec415b822211c41238343003e304417d87131bc23b74a0c818f0e421de41688bd711b2294a088c111048e0244b288ac882230244123811110d205a42298343003e056c42d8ac9155654ac1f384390ec60da41ae87110d6221ec561881f0fe611dc0f7415b8c6e044412380910686007c32693a1116e22fc40f87f31102056c56585131559056e229952b10d20d741b487630e2a05ec0b4937b236617bc0ad8477265207bc1898749196617cc54c415b957e35145524111848e02441788ac908ca18dc0888d2f1055042e027800502b6042a180c04f0b4618dc326804f116622d447f882706024c6c201c0050216100c4d14301936626549d589a885ff) (ReplayFast.packedGroup 6 0x437c4688b26812302444c540c9ac8a30b2048cc070012503c20d8435190e05dcace935f01da03a431c846301220444064810529190246a07841b086a321c0bb959d26be03b42318639069603240828090819303242b0914c81d30364004935f10b6321c0b4800715b6103c55d40c9a46a1bcc0aa4091abe608ea004cc0701b20024543809115521c044ab4091950e002404887011315024654389a701b2002449c404981b22aa2004cc07039e00245b6400b800e2d12004ca8708c608549ee80090016012409781d70122118c0bf404981d22e3a004d3dd0c3a118c31c812f03ae14ac00596452b36175c00488768017012421d861d08c618e4741952510ee3abc11390a711fe05c40b680c9212a08ec3e9859f021a002c9254049842e1e14024417f82fe0bcc30e84630c72429c47f90950fa6167cacd85d7001321fc00495d0809319bc0248876842b001c5e24009a14e01242318639212a002411d405188c627c2004c0510ada228440288190011073e06c8ad68357001c5d7417f90ee566a0b0c4370c6e1c720acd64514e90476785906f0b3a4162074c3db2871036606c816101d605fc074811d0c6e0564a1e8c2d2b7a250c68c8c3082b305fc0b080e901b204740ac894316da308461888f3180d05660b08b92823b03ac4ab898712c6264c23782d30b1225dc9ce8c2c81d305fc06c80e9043a001c3da935d274e43c4148845b02ee03f49ca80bd023a11d40ac411d81d205840bf80d905224d740b4939501d643c4063811c82ff0584075817f172630c423782d326a62fb4478939d11fe26d20bfc0e902c203ac9ae90f102d2031c0bf8c2d287a4e7408ecb6d180e2e4c08e8bec82ff03acb22964d180d058606c80e9000e2b9c0898637185a0584ade8bc502fe06ac4a18d1883570364074800702c230c20bfc0d913150586089847b043a1ed49ae862f2992116c0bb946b059e0566219834126d5044eace811303561e1c950411388f613cc12181770226181c4b940d981d2094424e80d901d605646038325172605fc616816129d6240c855870c82c330a4592877f0b9e05820bfc475089a044c9d385e709ee25e20b0c3df11cd056607480d901d6094424e8b9302b256f42309645011230d20acc0e904a203645c980eb26ba43c40b480c702c22db408e964517e9047616384370786141c362835110f21d8c42a875e81b3226464e811d0bfa18240d881ab1aca03643df801881d30564a1e8a8701d2301c4d38b6c82b303a431b8c2d0b9e0952074c98b01d203ac543861d0882056485d9395036618cc0e783f502fe173432688b5104e08940b48147041105fe23c817e839f05649ce80e9185a301c0d0d64501d505660748a870656056460380eb03420f0c5f641a18c6e4e4422e8421036a4e4c30e8c39053e05a42e6934f0342082a0acc0eb180e08540ac8bf516e61e145cd415997da4b3c850866e81d32b9c1338c9d023a34dc0d881ab038a0c5431b800701d22f140ac8bf5184e2dcc60784650e050566603861d000e11940ac94210c9e17342b08155018e49541af926682b322cc45a88ff104e4b3cb068b5301aa2fa2074c61d0c6e03a40aa85610c9e22cc47f8ecb02b22f5a0e2ca6d02ba2a320d0c09909ed05fe0d988350422485404c833b09f505669678c08822f25acb1b91150201029e05386f080cb090c2ad823e80b710e42464055848e2932003c343000e03ac03286350466015442d859715ba0884326405584660d0c003806500560a3c2e7805b00aa0d0c0038b9308da08cc0e780650c6a00ac3268de1116a22fc0d090ab110205640bf8c87022e0c447418b5282b30a34526405b80aa08cc1a1800700ca18d42cb8b9302b2071402d4159822257dc4098b8280b70d0c01580071726019402a805b07e20cdc11981cf0c6a1934ae188bf125a25f444093031d061d8c6be895a80ab0cac1a1802b04660a3c003806502b20152147d4ad2b8105662cb81c480ab0d0c01583f9000e2e4c23681cf00ca165c32395c31bc224b40c781a102fe11440ac85e5015201544ba428d9d0629d213ec1092a0d091e17d88131259016e31a824700b625dc4098bd6848f016c5a94233839e00ac9b08a86844322cc47f94eb1725073e30e8343000e01943e58b9282eb429c0ba823a82f3028c047947d2aa5056610982090b9a24da08bc3f10fe9044630d8b7681ef173c5b9409188c64eac3cb9438800f0c641898006809318743808463009100b60548210800f262c015800726c20c5c603881b02220bc4048802c800f0c5c0038c0680ab05fc229833707e2554a016c3171591001e088802d01ee015408b84630c7256d4003802b12ae260c2438877214e08ec08281c506722bdcaa689871932263a08bc9b1127903de07b8055005600b40bf8453000e173c6168339022e185c30d95bd0466182c2eb8095183d045e01583390c72118c08b8b7708723434b3288770ad2429c11d81051286553457b8c1c822f00ac65e89111285015607b802d005652b43258c4f236e0f9402a402d800e00ac0168159022e071419c84630c72591c528892d12ae260c2248af7130e121c43b8879214e209c11d960d020a031c0e741599036045e088885f012311fc54f83e5022d00b6528802d2c8e46dc08883d5125d00b607b87011091001e015800707f2301c04886390056)) (q (ReplayFast.packedGroup 6 0x8c4590401f972601540d080e90442007c0758637286e030202ac01f0342056409780e9009e075c075834300a90686074801f01d609e407481d713ee03a431b801f01d6087c1a581a10c99087e0ac812f01d2013c31b801f01d60d0c10e87b508b654ac8ce816f185a2c8410f864d16da301c2fa878507b22fb41a384792a3a0cbc6ed421f803e03ac0d080e882df5914603415982b20cac4c5415981d2007c075821f044e05bc21b8b7f10f2209c2c9815881830304545415982b22a243368a5e82df05bc31b85d905f6193213cc46f13ba301c6798a8682df22d445f88271102164c0b74227843e03a400f80eb2c8e11bc4bd8cf31255087e07481d7003e03ac4c581a113ee03a4027935f0c6e20a20d0c8bf11022dfc603416f96fe29d2074c01f01d603a40b781a1043e267c1838a152c9a288c097822716421da4a5089d6843f0a7c0b741a182de06841958918834308c423780e92c8e0b4a0b7c0e908de007c075821f0342281c4cf816f1d5d068613c812f00122c840d0801e84f304bc0048b2108de148c53a421f81d2087c13c829d0c3a007c075831d13a90a76074899e84f3007c075823100125914590421f940e11bc004823105a10726601830714ed03a600f80eb043e03a461681c9055a593411341c98392087c00f80e9185a1d7414e421f843e0ab450e421f8392007c075829d117e220463e812f000a30b4237960713990726175898a81d350f410f405588ea18b422690fb25a6229c2c6401f95ae2e4c02a80e9039209e431c8231003e50dc5e242798462007c4f9815901b1072602a8231003e03a40e48279178907263dd8231003e267c1518a0728660722074c05501d20bac158822118610ac61ab8c0681d32a1c02a8231003e03a41788c310afa03b438990d508b63224a9588e500824e6c8ce928123be0ac2178c05502b230b2175c23114390b461688b208183186c31b80c080ab015456b41c993e64d4c51140559726262c02a81c92b82570c4fb95c108da0b4e175800883932e4c02a898b05a60ab40e442d3800a30b4ade87ae858f1acc401405585a60b1c17882f92c9a01543ab82f680ab002431c89f72b86187402a42f988e22c8413e875713990bc6169964d058e11c431c964705e200245f093770c9a22fc440897b12560e0422542f1ac8e1f8a175c9cd16410b1e169964d058e0bac4c582f117250bde00484710c72279435b8b8685e35934a3290a710ee2db47418c0685d72c84175827d17250bae4b7964512f90b4e0028c2d08e20b4c13e960513990b4e238960113990b46b2389cc858f427c00342a1927a0a8455b429599560a52156d09f001100160028d67001109e613c8d1085474cd407442a182122b6a14fc321001100ae0158914852f1dfc53742958ea62592147d1b9254e08b2146d39b23a905be0b78a1c8517282411f8bb084cf013c5044247a542090211fc16f14ed06b60d691cc82b3091c0ac823f039e0fcc55d423f847e05661958343048e191c0ac82670fbe08c4194875084cf4d7c0744159848e31440ac42478656091c118802b13e5091e1189645140d08fe18c80ea844f12cc51140e9846200140278a1f0462013c50a80e908e21cea074c32b063208c402780e9140a18644f087cb044d03a6118804f142e08c40278005143e1864118804f047e10dc1188005009e03a44f4964513c108fe00f80eb135908ee22088b52b1622fa074c46101d108ce3bf88a284630c8c004402187e20082113c00510ad08961ed87c88443075c1a6421f889a08c210ac5cd10e5073e0eb802a803f0d0c00f404f83ae013a0d4c4770dd5048e268812282e3087c44f416d85021a0a06cd56d05f102461898a4480932bdc859801880132db40038009035201245e28773064e113400395af02da1da4794824b164d01260b880090352113410d809101b2001c31790f10fb259341938317220e498c77d88c105221a7405f877522aa18cc0248cb51d2501260248aba82db2cc40b684911e5906a600480d9000e2b5c0b881a9150e30c4ab78bc48353593431c81a912864e2a0d4d64d2bd62a0419a831714b505c6048898a82db2f3c08dc24b166103de3bc936e818725ac104409186560022028d32f1781012654f8ab5078a2b0a005c3df0fb5002660380910012012431c80c30c32046c028800a8123030c0488b668017193c2b38954801301240618009001635fc5bb4009801201242318639018602445b48619023610dc07b817105ee438a07bc43708c618e407b90e28237030c00540498092030e061816d02360a2c4c540c3800e03640b6811b018606a443f88750541030e30c80c31265046e0b6811b039e3264618419b879e2ea208dc00902da18641758091000e046c0b8819b042a158c60b421588c618e42d2419b8c3210e45dc85d7236d046e004935d21e20b6417593a701b623ec0bb816d01220364003817115762b3c1ed85d70ac6046c328417f8c6e066a08dc8b3117e23fc44086c5156a046c99084651a02589c4698ac282e34d7487882d90936160a0b6c09118410446342811081d318d4074411188be592a086d5851a1903a62e790e28123301c5b689b1039e02446868877214e42540c78007001223fc31c84391982118c11d810510f22154431887d10a2340439096270ef218b46188bc51726298422d831307b6) (q (ReplayFast.packedGroup 6 0x1d3428f41cf899243c4063935d02ee4e9c07b825f005630b438d80e3093608ec03880a9033607cc232936b0367066c3b187c1000a06cc7a38f191e7a121443c887d039e203494e814083e707cc78c423ba1e24e9c9ae81770e3602fc2f0862f0f6a086c10885bd046314742b9851a831b4e6c8ce818d1952171ca5e84c2844f00145dd8ad10f062f9210fc01f03661194242887910aa218c10f82218e9a085210fc00516c62eec12b8b1e842b24d410a821f08d2138c81f421f89de584210cd39b0eea1d6492285c683e700145ad95a51765073e002886310aa25c44ac82571295071e49a8215202a13a47fc41b3800a2d220cdc00516562ecc1ef8b1682b7001460d4159974e2192088cb310ed22bea07bc321009d03a60028b0a80cf513c33e404f809e0146314802b00e630b2027c30f000a013c3b995ab0739013e9ae817721e2231407081690e1600ac6168c49213e015400f85292a261d8c03380e9009e18fc1e095d700a1019e002951326ba05dc87888c5213e126c624862f04364e743229393174e55ec8aa806900ce01742e388970eea08142d686a5063e20fa027c005009e2e9c07b410d886e044207bc005091221e44318bc906a22fc2074c00515b1013e31f8051214e21dc0274051800a529c5cb404f800a52c46758b9315fe042407b92e8805700140159363185d00ae027831702b2013c0288113038e00ac55d909f021900ae074802b00a3056407481b3038e056c59f810d0c76066c3bf88ab120642ac0288b468393178c6d0419b957a4bb40cd90b4821b1dfc9ad8463021a2d2a0adc04f01d2165c3eb815b0e59071e0ac8bae83670c3c02741ab8c861b220b7c5e30431056e23b86290436116c9ae93a724c64cc40bb869d0eea0cf43fc82c9059e0bd400c854b23da543a0acc15b02dd03a60ac80e902b70c5c02741238efe11c49a040e9ac8a007a027c04f01924d8c5be80c926c6013c074896f188e4d8c091846f260a242455d8ba5106e042411e4123889a1f7477d40e981924d8c027815b25da03a40d5843d216a0f3c5d240e98356013c064815b25da4d8c074812317522cfc77e412381924d8c09140e9809e03249b18bcb019221ac0ad8643213a0384a7f8427002a427c2cb862926c6086c38580e88357032402781aa82b7056c0649363009e09f455c41aba6c62eba0adc0c926c6013c4b64159800a2f32064c005185d013e027815b0191013e0278159188e301a0d4c5891805069695e82430343105ca34417f8c52190c8be8887045d05861e481a482b7110c7d44159ac8a001406487bb009e0d0c2cb801f0ee656ac40b8005089a0d0c0d993951df642ec19383210e9217f4ad790f90a723f441438b2e81935914064804f188e0d0c60681238c52190c10d90f1274e1f5c984838324c64cb499840eb850a048a074c5290c2a16543ad9512819359140278005186e001406480e92c9a302a074d35d08b618bca34801f08ea1f6496881f709250326002862f191e302a027d64515ae03246038343009e1eec3b98129131632d43b488888193007c0028adf009e0c8402a80c9000a2e741c98bf6819300141a187bb0ee656ac22683f5064e56bc5ba8c79165d03060028bfa80ab00144c8404fac8a301c0278b9f180e013c02a8adb089a1f7477d846f042e0a541908bf3066208f4a948b7080ab001461b404f889a1f6477d854480571f5c654401f800a302a004c09f0421001e20b8242800b00140d48006800b007c18c80eb001203a400281a90056013c69781a9000a06aa027c9ef134e2742015c00901d200140158d2f12cd00260648a65000b00144fb85cf00a900160d080c9000a570400f86370c9a22d445f88271102013c2c996410012289c67690c7288e348c4ec830d1411002606480052b8218dc326804f0882007c004829f018211940bf823b07ae0c2c59840c181920014ae086370c9a22d402790ab21a63042027c6370192001402789a10db22a3a027c0c92b82007c004804f086e05fc1eb830b0391013e00480c9003e0c3453b4005819200142a2863701822c8412a892c800b18dc064804f16420304002816104aa591a060cb2100aa032430e864d116a209c2c9964119da4e344ec4005800a0324060964d05f5030602780050182593431b864d116e207c02a80c9003e30b44cd939d047e2b240f9847102b609b451d40c1800a59344be404fac8a18dc074804f18a2246c504938d01822762027c0052c9a032453b40058192007c00295eb02b230b431a864d009e00240e3843708ca05fc1eb830b039208ec59841c9819229020e3c04f053e071a027c04f0192268448d8307142d071e06481c912f9056606495eb0c6e193445a882702b25914002804f0c8e06a40048267089e1f6419385e913921f1c7eb824b13b106a6187801e82b3013c06480551642100a064c1590192073c5e240c98352032400f8159043e18dc5bf887711fe22ac3bc81cf08fe075c530951d038e0c4c18186ba8193032410f41a995ae087c0ac8639086e1ccc5f6821f02b20f6421b93af10ee23fc31c88ab0ef2436c39084632b8a041411c818f08fe073c02781d7003e191c11081a921e21f7a0d4c313080e06a2110c1d70ea23d3cabc8400843f03ac60341a18632007a0acc0e9143903ae18b801e81d3007c187800881830c3400f40558012) (ReplayFast.packedGroup 6 0xc5c187812109920c6423d8113019206ac32193910c4a15e425a84c1185a461c1218667296e07e404287d70e920a9472d803d1b9a089c4a4830d06f21d8c021834502ba2c321a2c29708b2188caf7430d9ae604443b98344844f357c186822720050d4623d834da352032218ec39107d20f941e989f8856f11543eb82b68103020460b42eb8a3a0c7460b40ef81de51b415242ab85f2399c2978e68854b14641758c1684a7102460b423b8c761dfc2ea9340824718f4091422789de135c80242218bb6305a0cac3f3185906461f7825282eb1dfc61640b982ea423c05c909282eb05d43cd87a7210d05d6848879d20fd02e63d09084804b10f4232848510ee23fc858863f214e232c11c88792156209ca82862327b642f4870940b0d121d9401288a902ea06540c880b90efa1b943f6421f8982004c00a8e6082b7079c00240df9ac614340f2407787a22e82035c06b07c60f7411d406b84420f64113404f91ee4d8c0274061869a018403b83a500d60a94934810b063a056c320831500b101861a683a503f60aac233806100b2190410f840480c30e9403582ab069a119c0fd816503960d440fd83a500d605940e5834d055645243388467253201dc34b8b41274a018406f84aa86a33494059434da4ca01dc1a8851d069a0e945f183aa86a30e940fd82ab0aa2119c18c9568869b01dc1d284c9063a0aac135433d8316082a19ac77f11510cbe3eb8b02864b1f740b742f38bbe082a0d9c78b067a06ca014ce411e8a3d0c7a48f4700523cf208cc6450232534a10fc2f3043d068e23c9451048606f40d1408d811e023218ec31d065e0c9419a8e0a86973b840ec8eb6869319d4b3f43478c4e0322118d2830cc901fe03f807d04610d1672790831b8d0626639843d03110d0680d900d0a6639aa19ac32f09aa388a198cf1f1fca56846ef432f863a0c9427584d31c190c9627784ed0abd0c764a7945d09e2136c829431b8a06483a18ac5ff1cc90c4602984a8861b135ca55430b84ba46d44f743078b36167478a4305882e52fa0f9c18703e50bae1758df311223452180cee71b8a076475f42ff9dca076475e42fb8f2608cc02142f99ffa403c2988e6c85ef0bdc1f183d117a50bde58783cd16090b663c982d885eb10141b942f1984e1e245f441e792a20bc40ec81e71dc50bc66e081dd1b4d0bae6f982eb09c6132c70642eb9c02135c81642e18752162a16fc153053e461a16cc45900850b4e3008e7e85a3024c63342cf8c4a1dc498b860926290b2630092c0858b304c9ab404d809a4cfa158c6712901036663d80d8855b4d8c06e80048547119473140c18182409a14fc08f013207f4101814d028e447a14ecc650c8618a416c817d09ee2a5a148c5df085109fe26b84e320124844800427d8c821f74312849684f31da45a342718042067a136c925019a295a098cdc51c9a04c474741eb82b218520f2cd631b4e079475541e984da0e2c0f581e91b3509b66d58eff03ce3ab2133cc95188a0764656421f862e087a12fcc470191095e9dc87fd244102360fd808c84ab10f4987424d8a22458211ec4e3047901861558060819f3ddc2ce8f62800b0014067423f800a205a11ec0050ae108ee0028bb2846300144e54227800a2bfa110c005162d087e0028b96843350eca6341f3880e26fc39a8eb4839f01b402f8518838f483428c41a1838e249c0d08928838f29fc2b28a7a8373079c76241b38ee61d820d7cdcb0f863e020d0c5651255066e31490c3003d06362ee864106c105663db87b90cf903de314942e812730b416f809281d312646a380428127024c1918b468127024c19184652c8a293c8708b78812700146179309012502f6389824d1a7210b498b4093968a59145b94051805630b49c981a12721007e028801e80df01bc6aa9017203a1e94846406f8ec622b480b907d0f56407a00fc005003e56ac3b9806f1f2d007e00f8d2100df1d2400fc06f003e0014ad5959680df1f7c00fc0f7005630b4317845b26ba43c40e7806f040a07dc00f818d24c5007e9ae806f040207dc10281cf0ad643c4063817701ee116c0158c2d017a54ac305939b003e4e74322939300d208aa00fd52b0ec60f0400f8093043d02f69ae806f040208140e7856b21e203dc12f845b0c5e1ed40158c2d04360a44a359393017a007c04983ff073208840028cf5163d024e1fb8221044d01be0e7935d005630b4049926326621a74037820303ea0862049c1cf0ad643c406393a701ee097c22d806f00e2024c0cd80af03e6018ca5e84652a560b840d94093a1e24e9c9ae817700de024c00c80bf03ea080c0e7862f0f6a00ac61680e902b24dac9cd924482b3171cabd936a81d300ac616821b01d2486496c83ba81d31d341c4815a80df00140e7856b01ee097c0158c2d00de08440dc81bb035e2e9c07482310b0e071a074c2c526d60c4c9cd827e80df00ac61680f726ba05dc0e7856b274e097c878862f0f6a086c0fc8159033608c443285b11fa602fc00c806f1b9a0eec0748042846300148dd8b1e82b300142b5825f21e20b14118860b2236056c1388158846343c422d862f0f6a086ca3580bf1fa61ba40ad41cfa1e24d740158c2d0bc2073c9988feb046208043a2851e8463073c0158c2d047602a40cd8f4e839f00ac61685e126ba05dc87881cf040208c425d860b0936))))) (q (q (q (ReplayFast.packedGroup 6 0x2a4c0058aa0826b092c54e40039e3e000c6da81351d01046e18b83dd2c9a0cac06486bd047e04a419383210af20d0c99e8e8102362dc21eec0c9064230841ee8e5f0fba0c84195956287bb032412f8321062e0c9c19587dd24fa0f7c8de800507ba0f840f243dd86561f741ef8005064249f4a5e961b062e097c8c98629064e0f7403d807d153a0ddc61681cd19c10f8603d8dca87bf18a41ef43dd87ba49f21efc02b25ee30b21eed1bd1b1d0f6e3a48dc287b3177419743d783d61ec212ac6fd04a90f560f58f4487a759247b441c388f212dc15a85fd048642b40de814503850f267a0831906520c8c0978db9078a396c79e80231e8e1cfc177891329d90f1663492bb23750bf637e812b14f1081e2ef809282cf171c27f8270829303240468325017302341fc80c903f6081c3ee8669074a439434787dd0cd21dcc3a587dd0171033e1bb84b0811b033c56b808d019207ec10382010782190c97692bd0292090c217810508ba11ec0b38859039217fc25891c10ef2301c5c98a870876121443b898b0d2a2fa417e8b248787304c97b43ad82ea010a151c3ad1ec63ddc1888f56843308641b883891ed508667aa82c51ea503a61188f6c81b33e047ae83891f11033e06780d9054607ec1038219241e489407440cf81b20a8c90781fb040e086406780e9075a00dc1a484a884330a8c10c8c08875b0eb41af83891ea10eb67b0833f1ea90eaea1c884e8547036406481fb040e0a8a10cc0d9019207ec103821905470a8c1d2d2f7066b17fc60992b716310a8e3a6814e843330b406c808d0782081c31e81fb241e03a43bc879311520a8c1f8843714c9036604680c907820864616816f0fae03646c1815d07820cd4538964507e2299a06cc16f0fae30b453a8c0d02ba2f5406c83f1175d086604680c903f6081c1d2818d0c820f041bb91b10bfe304c3bc8219115250ec4128c012a12303210cc21914e90e9610381fb0192029404683c106ee304c3bc892d115225f21cec8a912810e663208e5d09f20c542e1438d814a0b4467b8773071a417c1629056871b0d5c19f903883370b443b9904920f60c44832414f8c820c541c68270811b03240cd82010c5208bc20c917d040e053c06d83150119059e100820703f603240a48643048611ecaa092bc8293190c1218421257a02640a484f7062a059a067c0cf1dc90e4e1e090b48723139c60b438b89d2305a1c4c4e5182d0e062b28c1686ff138c60b437189c2305a03cc079182d0db62768c1686d7174c60b436989ba305a1b3c4db182d0d7e26c8c1686bb135c60b435789aa305a1aac4d3182d0d162688c16867f133c60b4311899a305a186c4cb182d0c2e2788c16860f13bc60b42c589d6305a0f5c6d7182d07a60f581e883c304bc0f042718bbe0b1211ec3f104e1008e011823c859b075c373429d82ee0a7215bc12f033504ae09580c885434c1c0644295856e0322126c699049909fe140836682b30564166426f87c60f641e68af284bb097418589c284db18a48be803311d1096e907964902c905e6101820702f108fe14a82a08463137c60b4227a9a20dcc0cf962503a9085634d947e83d70c1c78685a120f903a60748bde83d33c0c82e859f20cd079654e810915dd078e320823080fb01f460b41e184da397c59b41df8cd60c420eec3e707c1076e02f94e3235a07320d8c21303a600120a1c1b1028607920adc20b02b502c600880150161068e20381a3080907469cd84c2836307a46f881dd03c2367a0d5c6cf0d860a92096c017002a04b20b2c2150a3e305a0a1c1db03c6077c6d141218a663fda07ccc1704b63d7203fc77f131901963b9873502223b42018c0f50062154c03f8c170aea01948c380c880cb019401885430aa61c5c03f8c17063211ec06485e3215a090c7fd8121153633ea032c0310a86154c03f8c17043a191403286db097209fa032c70f044e1c12018c31701f200c4064864300ca0c6423d8243061e0482032c0c90c8603e40329265006201fc60b857523622ef495487cd0ee6131c281850108020b9433883131cb23734089c1111e9503e6189807f182e019401884bb0aea0c64a7b80f90226032425c8645043a18942ee8c55073e147c1aa849f0a8216e40f5411380620c5c3a48405063a3d3a07cc0650c8a11ecaed403195ce00c407ac643019100c60329265022601fc60b857501ea17b418780f900621a9c08fc5e3019103e618c847b01f24694a3940f5802a00340d8835480cb09bc189807f182e0c6423d806501ea03243218625235246c43c98243023e521c0a18a9b02ca0c3c07c416588f6090c0b2807f182e15d410e87cd045e1dcc20f833f1ff6153c29282a50db61b7c33e40f580ca09bc0d5823e80cb09bc03f8c170aea0c6423d84a101e603d469c806503a2224c064426f80fe305c2ba826f02e6128428b85dd019109fe03f8c1704de15d46a8817284df00c40b9422782b25662090d45b03a203e2060c72b0dba09ba042c643296e461a03fc4c906320c5c189808501660c74202807f02420304064864508f6189429f866282430c4c18b8085080a0c7418c84c90166089c03fc5790e9a015403f8df881830c4c18b8085080a0c743c981210af21d340604121862e0c4c04284c9063202cc1a8812109820c742028227844e1d246fc827f202502161a883030626) (ReplayFast.packedGroup 6 0x2a0204dc08901920f94362887b0fe610e4321812b004629c43ca8781044a2a4453383d705220012044c0350e861d2406486430652008c1958a7314760bf40f58f82806b03242c2832b070629dc0648643006a05148568421048a4af42c2866907060ca41918089000a07fc0fc9537040d02261958329019216141c18643006a0514856847901121174333812b0c2e0c6404d40358192161432186670c2e0e0c095832906320cac01a92ed000a29d408a83e3147d0456232809b8136040e52e825514ad026e545854714fd02260448a3b07a229a2044c3e3079a28e201ac0c90b0a19a41c180350bbe0712032c28906ba3f8a022d0111bee0d748034035819216141948319122600d4321838302560cac1918005080a0c74022827f00c901161918329008a396c195831d080a001406480350b0a05543218669070604ac01180891bd6358c2108417042a0ac41be82a4808b0cac194831d080a03242c286430cce19a401185eb0632244c01a8155022a17fc1c1812b064601140448deb0842105cb1182b12a7a27d2044c4052bfa0c74b4582a50e7e04845404045800a061c0328d631b9a4e941548044806b03242c286690c86199c1c1832900460cac0a3814d19ee0a7c95e8245215a475c916842108ba11e401a82f514ee101418e839b0c2e2a140448a62804703243218319043a0cac191858123620ca40118147029a026c05292bd048a42b493984210846109c23c8103009a101418e95531c7e09740d4800500ca07946ad82ab14ed07963a48282835303240a392bd029a0ca4321877101ce1d0c93b855880470ca406486430b020cac191812f03521dc4449818d0e921d0c0de8405063a1e4c0f28a41052e40447c68df7203e008c1498fff1cb63eea0f2c0c90c86039c2c0833509ea59820d4c0c90c8646c42c081e50c5207240298005035210e41f38409082b42d461944098192190c8d885810c52014c0e48005035210e423283e7090621e4855887711fe4cbc9828c2683530c641958c0d035211bc5c441a9835230220f2c32901920cac0f285e30bba00145208a7705f310e41f182aba16a2a320f2c3290192190c8d8858106320cac19186690e921d0c17581651de6396c155846505f2291459286fd03c90be619183291cb633d2155ca7314760bf4087412185f20484155433587de0324a078c8701ba0cd412243ef81924af46f58145082906f632184792352090c0de8576866b051c15782a485c310ec4cb41e787ba36fa0cfd06d20aa58fc7834159826a38aa056c0c90c4a08640d781590cb619640f380ad19ee0cd2056c0b307de16c42d98063246202b47cf8035082e067a0f3c443076105660648625043200140ac82a9094644ac67b95fd0d460b840f341598192056407441c19b8610246e041598192110432e815908923d720dcc417227906be22681c10192189410c8005085a06bc32e8749088e128c90e8cf70ce205541be82ea835f19a40a981af1eba3e046e5891f037111360e080c9092a111c32e815308933e041c88dca888f0704220c0c90cd21d2407441c18192196c32c844103823dd4221837100c6449c7c444439eea0dfc6e544418192196c32c8625076110fe90684a322561a8c7ef43b19eba3dd41548cf71f120c1c6e543359eba07067ba830d1ed1056610c80c9085a0d1c19b86050bfa17fc19a8505038217041ad952d07621e343c58c612a920564aa342198192177c0dd83f1066a0842074c0d90cba0864074435b8bfa17fc1ad4429885210fc7ab830d1ec510fe1b883571ea110de1a28df888673cfc79e833f1e8910b631480c886b746242e0410787e20cdc104835b0146105c08343d784420f5a214cf5f1ea60cfc7b643c7868a416a12ec2d5087e2cfa0b9c57f0191019e3838066824f0c3c27981731f9501960c38064824b101ca66411d8afe101c1668f40817717740e940ab823a02ac2cf859b1e0100c605d81270062049203bc25d00ee2c041e38af480ef46d403b440f9c620e247034409871236ea201c04319921e943d18f7687f345a40c5402b805630b21f6d03b20b20d1470f4317817e0c5a1eecf6d07163d4a190c32107b90fae708830d1c390f8674383691d190f766dd8dc3067e36f21ecc1eb1b850f4e2ef90f6864f0a8c020889486430c847ab83451ec50c861b4838b1ea10c5e29e852885df02a40a4427da1820eea125c00d095103a67ab80e91eed08fea4b867901ad05467ba8f5d06e20c341e98f8882970324314864302a2052c54b41e58cc6185c61d4199ac6e05520cac57f07b104d670c85331b15000e19580031315002e8ba8ced0ee63b02001c3dd019215e431287dd0006199c09a80c90c820652001c00b00060f7406486bd062e0cac225413587ba032435e8ad680170f7406486bd06560c5c09487dd1d25000e1ee80c90d7a2b5c18b8cb506560c5c1ee80c90fba1af42bc862525ee0c9c19082d30252593461683df02de000c0058e89026a3a3439f96490aaa3a1c126835d1b1d04d60f58307165a122c574411b9cb63a84177910a801729940cc872c80070c9c18b832107ba032435e800b06561f742bc8343267a09f400181350252046cb26888c826b04240f2824b1671000e09480028017046c19383dd064203242bc8343267a1af43ee8317065609f43348c2d025217340018769026a)) (q (ReplayFast.packedGroup 6 0xaec05d80c38126301a05dd54906f2573c37140b58646054c052808f0632516467b8429098a19c417d9261050501b6b228af31ae6102c54a402f80460014064803500da178c05a83230b0a00bc15280830cae196c00090f309821f3c25f801302aa19e433b81010436087a05ac4a52256030a041c0c90b0a0c8c26087cf255612fc009800d02aa1d3c08093bd055a4e6c9b5402f8192001403685e3006a5924002831925761d2419180bb0412085405a83230192001405d8209042a1d2403685e305521cfc18c92bb0b0a00d4097802f0f2608cc5918f8d0a5e413a017cf1f005e0354041834301a6189c14687c481ab1a343499036805f3c7c72a802f1bf9020e6d4824f1076210c42287ff010636bc6ef8e09115e37ba069c77302223c2470e90571fd203ac81c40bb8e920324002806d0bc60aa418c92bb0b0a00d401183232482055408b82ad1cfa1dcc3c9827f022208cc1f6809b813640bc1ae8e0481370dfc1f5406d806a03240028023042206c40af81d500da161497c80458e920baa01ac0050192177c2c292f90e9200d4022821103620bac0b285bf010b4db40374045867203242ef82c90646051c0a680a5033a053c062922d2bc100d606480730bbe4be43a4858502c600d40528cf701d100d610881b102ca057c68340238656032401a8045273a0ca4011800505224e4c1ff814707a5008e191832b00460324321812b2aaa011408c8319273a0ca413b858508d600d40eb8405063a02142408f2f1e8221e441390ab011250e43bb94d716ed02265c78be904c62c92042c0350656300c1958329019201149ce81d7063a10142c28643025600d401182230646021405d8089013604843a1839a8137396c04d40bb8516061c6338ed0813716641bc962311e902161958329019201149ce81d7063a10142c28643025600d4191877323c2021404481212bfa4db405d408986520324022939d0656101401182230c860c8c0a292bd048a42b421095652ab102160648643025600d40228585064647841958329273a0c74202814d10620482022c03518420214011803501920114976800501120c8c447809a810b021418c8b9f010a0c8c5bb808908c24344011408582660322022c32b008a0324321812b181a00d418c832301a90116022832b063211ac191802301920ca42c08035010a319405285e302de042c3a481651cb6021e3c9804319ea08ca042c793063a010c17894390efe2dca022c04500cb1614064404da4da0a92022c0c9010a4af49368035010e032490e802304460c8cb1b814d010a0cac32190ad08f2034c22c8427048a4af410e83190652108c0268793025603bc15283ed0e9219a46f68d4b008a089c3b982d11626019471b40878192190c04290ad08460ca4043815505be026430080c5048d034e0648643010a42b423c8421048a4af4194802304460c8c069826b245a554c04940d38046088c01a8323019202140aa963701a6190c85684790842091495e8329065648740b28ded1a9654dc04940d38192190c04290ad08f2108412292bd02560ca4011822306561d243348ded1a9608fc0494085819200d40118223028e1f3c04280890126034c3a482a902a1034e32182a505d657f421f94b6811300d41958c010192190c095832b181a0c6419180d2810b1f3c0a2814701120212081cc0d01ab3004069cc09170e17dc5ac4089806a00143e781470646008c194808901a62c8c0408dbd1b9636fc1ab83da81a7035404dd42d16dd022601a802306560c8c60080d516b1021e95e81550162076a042ce451c8e0d746c240358652032432187710e86021416e80c90c4a0cac18c846b0c86008c01a844501ce17342bd8bed079e1e0424190b510ee2c9c02d808700a62e52043c867072a1fac866403586560c8c01a8b58810b4e740de8088806b0324321877106460cac011812b2aaa15ec0d487490c4a0ca401a80e70632021c85d8c650bc601cc23584c104ee0a9472d8aeb0bc617341f281eb1b9a120c042820510f6034c7ef4087819215ec0d483290656021c9ce8405063a0ca419183c915d5021e19180c90c861dc43a180e70bd606f43c9808716e500d6064864301ce008c1118319064604ac01a82070206118404d4103967a273c5d58b3281372d145b88b6513ad00d619581928047032419180231496052c1c192a907de1d0c01a8c8701ba0abcb3040358646008c1958b5908ca0c8c0118b6701920c8c0118a4b02960e0c3a1874906520fbc954832b006a5a2c08181151bda046412881bf0f3e0c746b28120806b032419180231496052c314864302560724029800507ce00d406483230046292c314814b00a60e0c3a4832907de4aa4321832b03860ad407b8ded280a01b4a7f81cf26da071cb114035a37e105430f8279101d008e0648643004600d42bd877101ce2a1c1f7968b0e920cd2044c6430136039a02dc1eb00b60f9467e4035804603242c280350e92022403a83ef2d16045408c8251037e1e7c6b2826d0549045606486290bd61e7c16f82a482074e7404dd2ed0bd50226064864302560ca4044846501364e74976800505f2291451e85891485026e18c808908ca0324321812b0652026c52a8a5d14ae28dc1e5861f0205026e04480c90c8604ac194832b0136291451e82750a8d026e04483e50d8a21e4855809b265e) (ReplayFast.packedGroup 6 0x3d5c1bf83dc80db0cac1948b1107ce00ba01ac02f285a00d2026c3e9010207c201ac02306562b1c1f9802f8632032450e802f0c4a15ec9ab82dd08ca0c8c03682e1012600d42f185cd06520a54041866705a6046c02681eb07ca021c24183f110f61fcc20687b0810f408414a873f017621bc69c4083943a0b74064802f0c4a15ec9ab806d01260a54194846506460b8401a85e30b9a1d243a1804d03d60f94241887b0fe61ecc3d880830ec61de40a6840d07e20cdc3b783b90776588c86080ee81070c8c19580c9143a00bc312857b26ae0b7403683290126156472d8f45011a0fc4489808680db0b740648035143a178c01786250af64d5c011832b055a4d7ca078c8701da020c20c841702d2080c10281f902aa155c19483190e921f3c29382a527be05b41da811100da2c240868afc810715ecace80ed059d00d650e802f019215ec33482c901ce18949ab832306520a843a1874902364c5c0a682eb24ca00d467a804d965a2ca4651935a806b0ca41958b1106460324312857b26ae19a43a480e70e864c5c0a682eb24ca0b24194811b19e900be0648005005e0ca4041804d0b0a00d2047c4a70d46026a01ac08f006a0c8c04c814d02ca00f40808017014606ec19e40a3813200d4047814d02ca00f417581650646035a04cc035011e0c6404c8023028e0594051809306560a8406940a38376082c684812d031502660aa80a50292026465781bb241d02660648315013219046364099814a33dc19582a1011e00d4052838d033500d601a808f819216146264035806a0324047858102c60594175809901ca12ac8c6809b8692162a04cc16302aa45f4929817d19d1023e064879f0b0a059201ac0c9028e05340a98099011e49cc01a82c90032106c062404d8192161406480050bc60ca4017802302160484002802f0652020c08a81190192177c05181b70216178c02680c90bbe178c195828d227e026c39f8e9505a1046606485df0146024c0ff81b70216178c19583230e92046415290c12c662c4c33882591b99046608580c90bbe0cac09182d10231048e06486570255046606485e309461a8c338920d0e92177c049832b0232303418c827b08e20a1c51d8af52ae22c5208ac005005e0ca4041810b0192177c2f185cd0656045409986570e920a94906912b094a1e7c2518209001a024c33886a3078204ac08c82d1063209ec1438123162904ce002802f0652045408580c90bc604cc09a8145061a0d7470341459c2a0dfc81841359c420f1c7a9409b8136415c70e8345207104ce06485e300460486252921d02aa0c6449041158192045431485e30bbe43040908205045e4b9c3f441218192178c2ef90c125ce0eea08ac0c90bc6177c08a810b8192177c2f18149011e07f467b8319021610a41de827c82174ecc91283ba820f1d242144083865200bc00283230106023c08581fd04060c64083410b811e054c0a6814701920c8c18a82c90216067436381ac82170fc419b80c504ca108c20d955303ea5402041c005005e03241568083019216140648669008a0fc410881b7036206040dd8323022a4e6406bc10b0955020e002802f07e20cdc06482ad06520c8c2f185df2bfa161418c813501ae0a9404181330fae1314365814481af178c1f883370242035c35f814583720ac206bc3f1066e035c37184172a9207e41da4135864643040d582a504f6487c0cc411586460452099c0690331028e0fc850922f90196839837f1c55016e1b8838b1c3500be002802f00ca028c02d80c90bbe0cac16c405b8192177c2f185cd07820c8c04983fb0f261194099805b026a0dd202dca4b14860a5c02d41358756010a099c32305c20e4a090c7490e7e442208cc02315ad028e06480a3005d0196064802f00ca028e156832b0c25019600280a300ca0c640648581014a356c3a4816526ae04841cf81188243059401180c902aa248408cd18d0cd603ae699858a80cb0324051864102560192044d1790e3d0196051802f000a019404480c90cd20f04195832306520c6405c87490e8649bc23581651cb644ac90e84a3021e082c0aa8d33031e04147c680eb0f022c02044c0c90cd20f04195832306520c6405c874924de11ac0b28e5b225648741058155031e041408c83311ba20b141b681350112378a08cc32906560c8c0758c0d161e040e37e8ae481d7008c19182e1090621dc853823715ad0166320910300b22c62051c02f0192001407585850646040c05182bf05d6045626087cf0331040e1958023019202e43348115094a045a075c02f019200141918581014a03ac08c86710242040c28b4121823219c40648581014a0c8c34c810305d504661958023019216040528669022a12ac08bc74902c90456007800d12d6082c36383fe81d700bc1e0800507f6024c075410b8ce2040e2639253033103ae011832b18122ebc5ea8b8b158d03566e58f5d068a3da2017c329005d030e05a8e251c060e2471540b5816a41041859046816b0e2c1c89078806b05dc8be402f800a0cac1918035005e051c0a680b5025643c415086090186080c04c84552a8612bc0bc40b58632054c0a680c9064602d433487490e860354075843524e60b82075c79301d6402c2068bed1f1a0f3c48240eb98463bf45f340d58656034e1918102816b02940a680c906560c8c101917d016a))) (q (q (ReplayFast.packedGroup 6 0x1784108809527ea0eec3c6878b0e0e0b2c02486c7067600fc18283b4807f06cc0168001037656b4028803f041d014600085e12aea2322016c1bb00021784016400180a21d340004051803606ec02880c90bbe0f7c97b83c305e608441ad82190f1a56c4261405183760144064408386160e44825407b881e38a2000c00126160322000c00100ab177c06440018376000402a821106b601de9ab80c880e70db41aa82311bf5015606481bb029d00060dd8001195e00be1fb8148800306ec88d800107760fd43f48c1304e2082c08b80550fbe54ac5594001800206ec2dd85b70e920594017820b22560e5c2a7806b99f2032202ec92f073a248a017c02f00ba354c1858c5280bb0db41628c5a805f00bc62b405580aa032402e877280ab03243eb80c900d60fc402a877280d701ac2ef921280d7177c0dd83a480bb02b403940558c4e4bda028c5df0749013e72f8b67019a29fa01dd009086e4002018c63b08ca428c455401f810e41140418e28800f0324003825f003600c4488801e8063001c84f825f003618b4018822f114e49cc0718c81065900c6003801b0c86105c12294ff007603cc16b80308077001c2bc8453000e0e1c20b86430486057c89d80990705001e12f803b0192013c321862900a20a748be822f01ca036c95080068077032400d803b01ee060c0bd879908a649cc321825f024e0cb407080a50346190c01d845324e603dc0bd825f03061e64093832d118a53fc17382ed2612017402a800501260f14b11807b0ec6463403e8dbb1b8a2c4c59885352bdd015601d8453000a097c064927301ee1e640bd818305ee101400d805d024e0cb46dc809300f601f201dc00500d600ec064805500fa01dc03dc629019d01de002803b00d6032402a807b04be11e44298407059a1dcc0894055825e0174321825f018e015423c91a9048601d4082818f0b9a04e4405881f014607c202ac3fd1b7209bc03b403b803601ac12f80550c52017404b800f01e200eca358245080e097c196830318d2252204bc05500ba18a4035825f05ae0ff4049809b232209148cb822e8127015404983b705ce0f12035c06b003643c4002825f0ee6101c1668cca80d701ac8be909d0036026c0af913b0c8618a454b8105031e05a4147805d000a097c0588d851b760cb403a83030b9a07b4410880d027e15842988383012e2c92058c07d023a101c16681371c8101ae12f800500d643c409240a58c52109c20f8b5f045d028e12f82cc813718a432181a481331d0c2ac405d80ba017c3f294f722f9017632192bd0486017420b94fa812723dc4a34035806a3d4a046c2210895021e0438367072240c2043ce150622381a041c34520c501b603690331bfa0d9c814406d80da0e441a2905080db38241888e16809b486497340359b7e0d147af40239b760d747a8401b806a30b400d80c90c82161433180c9003619042c2836306460b7417080c90bfe006c320802308ca121c43b943b15ad00be6a783071ab9006e06485850192006c31285dd0c8200bc0eb832b065201b402684070106199c3a483d4810700bc0eb83290632020c19581f2810700bc0eb8023011a024a026c01b00da03740418087019201b42ee85cd005e008c19182dd05c22b5c9d7887b103e01340cb8bec810f0ca45934083865203242ee85cd164e00bc04081eb05ba00bc19182e108ca208c2438cff02d221f443d877910a2207c3f9829b053207c43d9824904c2063c3b18fdf17b101b6036802e803700bc00d806d87d201b203cc1e7010636ec1b88dc28037006c04d80c90bba00bc0eb832b06521d0c043401b8036026c0648641005e075c195809900f218a4333832906321d2420382a5285e3bcc1b28cf5164d020e183808280f3026c03c8329005e075c19580c9080e1f5c8844079865201e400d809b013202dc06380c90bba190401781d706560c8c2028407035e0cdc333874900020a94051848910f2209c855877714964cbc54740a38b6616c4017832b0646303418c8ef3077e10947e980bf020200e401d830119ea040a04cc0790036053405b4079813603242ee8641005e075c011832b06460ca418c8405080e06bc03c8071029a02343338c030e9234145b382e109022c9443e81eb10a2392c15c8f8280f3032401781d701360cac19484050bba101c0d780790e924caa03cc0c9005e0ca42ee8b2501020f6200dc0c90bba0aa467b9111094a128c006867100360ca418c827b19ea2c9200dc0c90bba128c9ba809b0146444489583430f3e19c433f84a50036487467b82a9005e0c8c05280991e3e02c4040807903b2093c41d9131119e03143978e75017641ca062c5cd033e02ec71e85b31ce502ee16d8a4b019605ac3f040b199ee36fa04cc0c90bba00bc04c830706ae02c42d98d850a660c02058cd890a66383a04cc0c90bba00bc04c8158814b03242ee8eb91d7a0c1c6ce40a3805e075c1958329080d026e06485dd005e026c1548cf7225612942519375243a003433880a5068202c46f78cd906d2028a058c3071b0e14cc6fa40a586520c6413d816d1649026e06485dd01363d0479e8371061a3d142828f3e813703242ee8db901363d02051c5b32005026e1bf8f3c81333db417f835d0b663d8a049c0ed190e46cc47293f6811b00bc0eb80c9029a02c41364087880a101c0d7932a8107) (ReplayFast.packedGroup 6 0x30b42cf8f12816b337c2cb80db0c2a16e4789838f00ae212c8e292210f3a3b647e190888097012c7ac408b87663d62044cd6b1a6a1a640454087804e380c715804b8d32092c893402799be1b4c0258e0318be009c71282c51c36021c7198fc31b4a1a84052853b009a446c7c68de50112165c06d91110c2a043c2dc84311b650136052853b00990226616926d0b3e36ca043c0270f4e3892013c16f0b66009c895830102c5009e0b791111baa1a1c2d98db30b623e342d380db18be1b4c66f854f1b1a446c0138de5021e015c4239131049e0d0c3cd8e3323e20742025c0b5010e05bc025830719be16cc04481591edd02268958300810f02d402580872256254a043c30b060e0334836404b860e0c2c369804b20da021c860893121823fb493692e707421f3c7878f8d0a923a9402b80891ced021e1858307009641b48888fcf05260ecc88d8fed04d239dc06d85971ac2337c052853b0c2a48642dc8f8d1e1e0e3c02b884b109a47143ff92210e3e3b5c7528041010e0df2025c30719be058c0ac817102de165c2d885b322223e347838f1f1caa446c025868705263f9c1c78057108e212c89891c5049e48840d383431daa055c89d416f898205bc25f417180aa03c4260816f8ce2092a0b1c00500aa0e820acc0ad01ae14ec07485a7029f130425f80152ba902d618386d3016a40dc058904c8293143c67b41398272384c1af8e2e82730d9c185906682073ddc1ab8f6a82031dfc830409d9d0e0cfc7464083838202741c5830b1ea901ee03d808320fe0e2c82240e181c241a4818838b1c290386070833f06d2381a074c0a10c29038671883452095032607d84c0816f05c400788e8815f0874073824300d21f3c23d92751fa502a6713907d06d2418204ec09d0381028e6ac815a813b3ddc1c88f5680e705b4036c177019100ce036807300da00cc6ff830d1c150256963824d0082084a037c0a302b1017e3a4874b019500ce036835d06fe40aa010c0db016e048c28a80e11a661702004c0db00aa044c01080090152027425240218042002401980a9057a015495b840280b33a1474583891d1900ce01080090152015415140218582002602a801b0292040c02f803300b21b4c037800906e24d340b7820d0b7e100a004c0550da6145425c809f01b602dc1a38603019604d40a48055080623242df910d0ee648bc10686a506de0084004406f80b2040c0a4805503023cf202cc10300b201bc7ab402180aa052410686490042537a037c05f006605b202cc05f0066040c04a816d00aa052402c800300de03a40809243015d03a602a812102be04e40a4801b025203a44c28f451d1a2c941f2823481d33db40af80e880df01540a4851500de490c0b140af9e8a3ddc3d58f8480df01540a4820d0b7e01bc352830f24c101667b680550196052428a84b9013e036c05b83470c0604840af8139024604d402c81f5029e02bc3c5800929be029c354817d047a1dca053c67d0e52029a004c8b9001208f47d9818a815f01540a480db016e0d1ca9e816280b3052402a93f500b202bc074c52f1f0502be1418b24812b015402f80330206036c05b8001012a141407440958246036c2e0923d0545017e081805500be018c04a800102f20a8a019c055029202bc019820d02fe16fc282840283031eb47aa417f8e96052404f8055064d02be00d8173015d05f61b787308207040c00d817d02923cfa081c24d003605f47b187ad049a015400d817d006e41740818ed303ea051c091850b217205fa081c0db00aa006c0be824d20ba00dc0a481692952040c418817f8f52417a0bec03700c613e405741798b8e1afc06d822a82ef05dc162816e82ef05dc1aa8231205905de81a831120a505be064835f071240a20b6c05502d71d2406541258d3204920b3c3131299058e02a88c880bb4a8c02e415f80aa1d0c065411787e208140fb8181040204b46998125022d05667aa8f61061a3daa064c0c9206640ac1ab903e81930324828833f20d50326186837120b9002600480c880b30164064409b813603220aace950191054e17980c881d303a4064414f82ce03220a6c3250191052e0ca80c8828f2c6406441458fce032209fc18d019104e675080c8826f078c064413582c60322099c32f019104b613880c882574cac06441278f320322092c1df0191048e18a80c882430b2406440f781ee032208ec16f0191046e0bf80c882330adc06441158f3e0322089c42f019104461c180c8821b0ebc064410b870a0322081c3610191014e02980c880eb01d406441019c760322079d66d019103c69f480c881df49cc06440eda5da0322073d2bd019103968be80c881c74aa406440e18cd6032206ec2450191036e32080c881af195406440d38fae0322067c7dd019103362bc80c8819719a406440c58cce032205dc665019102de33180c88163197c06440ad8cb20322052c6250191028e0518f5f06223d4a051c35504623d4204ccf5f058a3d8a04bc35506be3db2049c77f0061021e33884a880cf45d41a74051a6120322024c51b04a500fe03e941e805b3ccc2d74009837600040b985e10fae1cdc0048325005a058c1dd878d0f163eac976818d10220ddc10893f5059204a43018617012a0e64196870700ce00fc17382e32b121aa40c5876304e611741418b1129b62cb201fc0010376)) (q (ReplayFast.packedGroup 6 0xecc742802f1c7203ec5fe912900560e2c746402f82e603341d98e850036261429b8e8f0e823a4a013c027003604a4066817319ee363c15483e0804f009c00d8129019a05cc0008e391d0e3a145fe83451b1d009e00d81290062006c0948173004e00bc04e8e848063033400d898502e63a1429b809d0e7a3a3a017c00102e60192013c17300020334002807d003604a46c9801b025205cc00080cd000a01f4013874b1b2d009e0b98001019a001403e801b02520d7c0138d94805730f461f80cd02e60ecc26184c12252364433b8d97062e0e240798d94804f02c46cc40238626101a010c3e7046900060008021029a301a000c021004600840a6802b004e046400093270efe024ca83890b26b610ec084888114ba52c40484001804205340158027023200044c08092800300ac00080ed0e59009e00d802f004e264a017cdb7004205344bd40278042008e069811c8043008c010874b00560004010802725ce03341d0920f0efe0dac83e90430716389a015c0011859009e1518021019a00040138037011d009e0008c2d004e1dfc09c80a8804f000401080cd00920d2425140218056008c00080cb0042011461680b9005e07ec1618793006900860009649241e000401180cb0042059401383a0805700c4015800102dd00ae0118033005500d60f480ab06ae0b140804033804605aa018c0310002008c12d806d058200ca018c023000200c412d803500630154011803100550156011800125ce48442014035804601ba018c02301290086011802100be00ae0158097020500ae04c8f608043000400d802b0042006cb1884c08043000400d802b00421c5c0898d3925ce5924907926d04163f0c2c5402180360322000c0db00aa044c000400981b6170c94785c48003008400486a10552015400080eb09450086010874d0062015400480d880631d2c010c00900aa00840188033224e3edc09a80090002015406d8123025a271410895b107f648f2018c009004201542828072804301540b2803500d900260b9811f027e00c40048213042200842df8057010a059202bc11f02e605aa010c2eb0a2e0104092400982e6047c09180cb013e0024256814703761d240104035895a0022018c13f02e6047c1778035025a015c07680311a66059468484aa80af05cc08f813305de00d40a992ef0196045c09180db00ee180c09f812102be04d402b82290036562202bc01b00ae3e6cad383f880af45d44c280671ee214cc727403585de05cc08f813303ee00c417585bf006a194c3b9858a806b04fc0b982ef023e00c40b282eb0b7e00d41cf918d0b1500d61778173003604fc08f81bb0062059490682eb0b7e01840da83c1026a05342c58cf5231a0174ad38f9a806305cc0b640278e8601aa011c05b023e015401180f102e21304b24814f00f219dc009808701ae02b406680268047006c01180d3016200c2011c023023e00d46778056806b006c08f803526ea1a840aa8030806b006c08f80a5017a02d2011c05b023e033c011803480b7015402d831b019a0524067c0b1023e1d2c07c405b80b6033c02a83ac819f047c02a92850692458c083405b80aa0c6c06781fd00aa30b402d8042819f015408f834922c6054205ac0cd0063033c0018055185a02d4603803126b610ec54540cf80aa05d203cc11f00aa05c4b248078817b02f406240c3819e301a027c04f0006301a027c04f000a03f44c5404f818610ec232804f0ac2262c0878ad301da2f9c065811d07621e041e785cd06e233fa087c11d070103f606187ef184103962328c210ff62fb2061c0c3150d013e06180e50006013c0d08a7f14ea03f41748a8a81fb01440a582e101262a22027c0e5018603f4028804f2ac503f600180e5021e300461280fd004a0f9c002410f88e2043ca608c0c821f1884238863f042e542441e8f171002209441686f50a5a1be448188fd0bf61f543e990bd0eaa0b1a07ecc01184a1c246b48623117632343bc877f171a2f9c5df8af91859039600180c312f624ac4c288bb12ea03944c78025111e4b141f289550322251a072c92b12f610ec02895250279030e061898b0ac210b402983811841030e0018c07185a158405a942d000902ee56d964502ba2f2c0938bf2816b04d4015408b997603f4072408986960da417f408799b6333419f838b19a20c6c6224065803648da02dc9c11dd5013601b84128047008c186837f1b79007600e804d1b8a0d747b7401d803a3d9202bc0cd015a035c02a84a3094a19d4339800f002214a42ca80e8809b371400e804d1eca0d9c7bc404d81623e3a025c0ad01ae1294251800f0cea19cc8bb80278a5203a200ec01d092a009c061804b016238d41c580b12115012e013801d00b60192013c749004e04bcb2480db0d820df48938cdf0262012c05d85a7018a012c006801301d203342948f330ce6324a025c42d014a03ea013c74b2c92036c2cb8fb7224e446c360801d019603145da80f1085a3e34aad8e3506fe3f9c7838ed5071e095c14082850dc61a6c78f401d8116009c044808722363d64025801d2222043a00ed11b1fde337c02681712d162ed47898f8d071e015c423884b226247140b7859701b6169c910854f22223b6473c8fd92436007433f8671049e130c1a188e4809b446c7f780a519be41e41b690730a7601347c680b524da) (q (ReplayFast.packedGroup 6 0xf9c0058005022210b40958c2d04761d8c9318006801310b4002800b025630b408880010011002e0698001018600340078a2318660fcc05d800a801f030c21e8093185a003600680d318610036061800501b6000450e800d1726003c56b939d0632222c5f6898b0f02010c2da80e302260394543400f887a11940028001143a0f9c242887d10a221dc47f90a721ba18fc012823927ce504c8588bed150e063c08287790e420c4c21690df164e014c130808103d60a62006c0c3001a2b5c6b4802a801b030c21e8465000228741f3848510ee4e745f68161178a00ac0008a1d0186034c6188c7710ee429ca328879104e23fc1f3846501b610f456b939d17da1e041a981890fa217c419987251b0230ec3b3800d16da104484d8c21150e044c09f80f70b9a01f40b48822801b0b543f8950900462a1a005c8bd189610f45454009940e0fcc563400787ce0fcc85a843d15b5001600580b102e61d2c007800700e2038400480f5043a033400085eb0946012c9ce8d330486006c004847b01ce5504007817300020334002800700fa03d4021807f0b961294306800c801f002c05680a1001203d40b9801b2d1602ba006c00b000205cc2f580ad0142001c0388009043a3f4c190400b803605cc0668009000e002c006874d00e201ec07a810d0002001403e8985010201c48998359094a1a84895937512aa003c7ef801d0dfa059ca2f400d82e6033400380710e8e0034154801e8017002407a810d002205cc00080cd000a001c03e801b030e002a008c00900ea0044004825f02e600040668005000e01f4038801b016200bc0ee801504be039c1a6968b08f2004a00ac0110012097c0b98001019a0014003807d0036077401780b1014201c400b809b2d16005200bc25f085a03d4000810b028a02bc009c40100750046004842d019a05cc000801b01ee05ec0c188e9002617ac00b8026800f006c0048011000e0064189811a8033006400d80090022001c01083132a81008600c801b0002002400880cd0042009e04d800900470c7c0034021885a2a6c4764019803600040b98009002210b407a835101ce2a5c08d8039002617ac00bc0a1085a087400d8b550059004e03a8008802305cc000801b0e961ce43a28003002202cc6ba82b3062615740098001003605cc0598281019a2ff400480f504820d3406e8d71084211e467b837305ca00a2009c00901ea00040b9801b009a09041a680dd2d1635c4210847906e60b9421940118e9a372a006c00902e63edc27e80e68013000c01b80090022009c0b98031000205cc2f580b1014233bc07940098002004c00680090022009c06681730e960c842b7800f2c71004e006800102e617ac00980b10022009c00ac74b01c1004e10d80ad01ae028406681730002130c07986770ade0c5c05b400d801200840008015001a23940c28013015a033400d8453061e51aa004c011004e008400080cd000a05cc01b80b101ae02b4004801701be099c074802300261bb406a800122362ed40348018804700dc06b800902e602b40138001019a001400b826701d2037c010801b107200cc88d8bb5250e006686f954e802f00dc0b980348013000401b81730bd6163c8bb80210c1a00dc0508611000205cc01380110bd603cc2d4858f06421cf401e80230012033400280df080a101c0f78017003100f606086e1014d008e2c885ea802f005c308860d006e02b4050802102e6099448e8032802f006c00b8021019a0c3c07f4017806e02b406b80a10012009c0108001019a001400d821b011608b407b8013002e02fc30a803d0046037a01ec5ab0399002600480378022009c0b9874b010500260b98009006b5a2c019c011004e05cc018c74b06410026004801b2b4e0044013802100020334002817301be00c43a5873921be446c190403180420004aa740098036569c0078027004200040b980090bd602b406b8001019a00142d485b501be099c07485290dda19ec33b86ef0f2211dc1d38308801300440138001019a00140b980310012050c9248032801300340088027000200241d491d0801305cc004942700671d2c0244031804e000406680a2805f03340b98114802305cc06684a5004e000400d802f02e603348998005001a010401e8011016202b49e984a3074619c42618031009602246e54031885610746208ce506f645d2008c041001a004400080cd000a05cc0ad81d31ab2072c1d4874d076604da017c0cd02e60aa2013c021000205cc00d83130165008656b800308e200ac00080cd000a05cc03e80270ac200bc22b80210276031c077402180a200040028109046a32ac5c6861f004221dc43c88ff215642c4a0994cf100e17e2010c235087a0084242402f803600ac31f800308e20004066800502e601f42b08c9b007e18c459c8b8d01a20504406802110fa50aa013c0270057006c4c54027800605cc00080cd000a01f4013801b025200ac01780b11b96009c00d8001019a04a40b9802b005e02c45fe8e53004e000406680050042000400d8173016603343a28d7505660c7ca2b8e5f16cd00be0b98001019a001403e801b1b8202cc5fe8e490e720a9c18f896103c100ae000808c804f006c0948001019a00140b98027005601f46428c831b1e0ecc023920f00c6141400780590ade03ca015c027003604a406681730002) (ReplayFast.packedGroup 1 0x1143a00140038003185a312c603400581b6006c0058005018a3dd4052804e800f2a1c00380011439001e001800908ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32558 : (runProg 6 (evenMask 217) (s32558,get4 s32558 0) p32558).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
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
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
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
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h39 h42 h60 h63 h64 h80 h88 h103 h106 h120 h124 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u17 := (R (R (R (R Z4621 u39 39) u42 42) u103 103) u106 106)
  have u81 := (R (R (R (R Z4622 u39 39) u42 42) u103 103) u106 106)
  have u33 := (R (R (R (R Z4623 u39 39) u42 42) u103 103) u106 106)
  have u97 := (R (R (R (R Z4624 u39 39) u42 42) u103 103) u106 106)
  have good : Claims4 f s32558 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3359,(R Z7696 u64 64),(R u1 Z3 1)⟩,⟨Z605,Z4996,Z605,Z605⟩,⟨(R Z1462 u124 124),(R (R Z5717 u39 39) u103 103),(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u109 Z2315 109),Z6842,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z161,Z3619,(R Z7826 u64 64),Z161⟩,⟨Z989,(R (R Z5158 u42 42) u106 106),Z989,Z989⟩,⟨(R (R Z1627 u16 16) u24 24),(R Z6100 u64 64),(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2523 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z298,Z3881,Z298,Z298⟩,⟨(R u88 Z1179 88),Z5352,(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1852,Z6396,Z1852,Z1852⟩,⟨(R Z2757 u56 56),Z7362,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z499,(R (R Z4860 u39 39) u103 103),Z499,Z499⟩,⟨Z1362,(R (R Z5524 u39 39) u103 103),Z1362,Z1362⟩,⟨Z2074,(R Z6708 u64 64),Z2074,Z2074⟩,⟨(R u63 (R u60 Z3006 60) 63),(R (R (R Z7473 u16 16) u64 64) u80 80),(R u63 (R u60 Z3006 60) 63),(R u63 (R u60 Z3006 60) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3436,(R Z7722 u64 64),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5031 u39 39) u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1489 93),(R (R (R (R Z5789 u39 39) u42 42) u103 103) u106 106),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2338 45),(R Z6862 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z183,Z3689,Z183,Z183⟩,⟨Z1018,Z5208,Z1018,Z1018⟩,⟨Z1751,Z6208,Z1751,Z1751⟩,⟨(R u113 Z2555 113),Z7092,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z343,Z4751,Z343,Z343⟩,⟨(R u120 (R u88 Z1242 88) 120),Z5380,(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1871,Z6512,Z1871,Z1871⟩,⟨Z2787,(R (R Z7404 u16 16) u80 80),Z2787,Z2787⟩⟩,⟨⟨Z531,(R (R Z4914 u42 42) u106 106),Z531,Z531⟩,⟨Z1392,Z5587,Z1392,Z1392⟩,⟨Z2209,Z6756,Z2209,Z2209⟩,⟨(R u60 Z3060 60),Z7494,(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3493,Z7749,(R u65 Z70 65)⟩,⟨(R Z772 u80 80),(R (R Z5081 u42 42) u106 106),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1506 29),Z5964,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z6935 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1034 88),Z5248,(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6284,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u113 Z2604 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4788,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1304 u81 81),Z5433,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z1957,Z6576,Z1957,Z1957⟩,⟨(R u120 Z2880 120),(R (R Z7436 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z554,Z4940,Z554,Z554⟩,⟨Z1413,(R (R Z5618 u42 42) u106 106),Z1413,Z1413⟩,⟨Z2236,(R (R Z6786 u16 16) u80 80),Z2236,Z2236⟩,⟨Z3195,Z7524,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3559,Z7780,(R u65 Z117 65)⟩,⟨Z936,Z5117,Z936,Z936⟩,⟨(R u29 Z1555 29),Z6016,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2482,Z6954,Z2482,Z2482⟩⟩,⟨⟨Z281,Z3823,Z281,Z281⟩,⟨(R u88 Z1122 88),(R (R Z5296 u42 42) u106 106),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1830,(R (R Z6332 u16 16) u80 80),Z1830,Z1830⟩,⟨(R u120 Z2667 120),(R (R Z7298 u16 16) u80 80),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4818 u39 39) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1345,(R (R Z5466 u42 42) u106 106),Z1345,Z1345⟩,⟨Z2030,Z6636,Z2030,Z2030⟩,⟨Z2942,(R (R Z7454 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z574,Z4968,Z574,Z574⟩,⟨(R u60 Z1429 60),(R (R Z5664 u39 39) u103 103),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2277,Z6811,Z2277,Z2277⟩,⟨Z3317,(R Z7587 u64 64),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3393,(R Z7704 u64 64),(R u1 Z12 1)⟩,⟨(R Z612 u80 80),(R (R Z5005 u42 42) u106 106),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1468 29),(R (R Z5726 u39 39) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2319 109),Z6848,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z165,Z3635,Z7834,Z165⟩,⟨Z997,(R (R Z5166 u39 39) u103 103),Z997,Z997⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z6132,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2527 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z308,Z3885,Z308,Z308⟩,⟨Z1200,Z5357,Z1200,Z1200⟩,⟨Z1856,Z6420,Z1856,Z1856⟩,⟨Z2768,Z7374,Z2768,Z2768⟩⟩,⟨⟨(R Z509 u106 106),Z4874,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1370,(R (R Z5535 u42 42) u106 106),Z1370,Z1370⟩,⟨Z2083,Z6722,Z2083,Z2083⟩,⟨(R u63 Z3018 63),(R (R (R Z7478 u16 16) u64 64) u80 80),(R u63 Z3018 63),(R u63 Z3018 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3455,Z7733,(R u1 Z42 1)⟩,⟨Z715,Z5042,Z715,Z715⟩,⟨(R u93 Z1493 93),(R (R Z5800 u42 42) u106 106),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2359 109),(R Z6868 u64 64),(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z187,Z3719,Z187,Z187⟩,⟨(R u88 Z1022 88),(R (R Z5214 u39 39) u103 103),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6228,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2574,(R Z7171 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z350 u103 103),Z4759,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u120 (R u88 Z1246 88) 120),(R (R Z5391 u39 39) u103 103),(R u120 (R u88 Z1246 88) 120),(R u120 (R u88 Z1246 88) 120)⟩,⟨(R (R Z1920 u97 97) u103 103),Z6528,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨(R u120 Z2817 120),(R (R Z7408 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z537,Z4922,Z537,Z537⟩,⟨Z1396,Z5596,Z1396,Z1396⟩,⟨Z2218,Z6766,Z2218,Z2218⟩,⟨(R u60 Z3067 60),Z7499,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3501,Z7756,(R u1 Z89 1)⟩,⟨Z883,Z5091,Z883,Z883⟩,⟨(R u29 Z1510 29),Z5976,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2446,(R (R Z6939 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z255,Z3773,Z255,Z255⟩,⟨(R u93 Z1070 93),(R (R Z5261 u42 42) u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1818,(R (R Z6300 u16 16) u80 80),Z1818,Z1818⟩,⟨(R u113 Z2614 113),Z7208,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z386,(R (R Z4792 u42 42) u106 106),Z386,Z386⟩,⟨Z1322,Z5438,Z1322,Z1322⟩,⟨Z1963,Z6592,Z1963,Z1963⟩,⟨(R u120 (R u88 Z2884 88) 120),(R (R Z7440 u16 16) u80 80),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z558,(R (R Z4945 u42 42) u106 106),Z558,Z558⟩,⟨(R u60 Z1417 60),(R (R Z5627 u39 39) u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2240,(R (R Z6791 u16 16) u80 80),Z2240,Z2240⟩,⟨Z3207,Z7533,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3574,(R Z7786 u64 64),(R u65 Z127 65)⟩,⟨(R Z960 u17 17),Z5127,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u29 Z1565 29),Z6036,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2486 u80 80),Z6984,(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z286,Z3861,Z286,Z286⟩,⟨(R u88 Z1134 88),(R (R Z5319 u39 39) u103 103),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1834,(R (R Z6341 u16 16) u80 80),Z1834,Z1834⟩,⟨(R u113 Z2713 113),(R (R Z7305 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z459,Z4828,Z459,Z459⟩,⟨Z1349,(R (R Z5474 u42 42) u106 106),Z1349,Z1349⟩,⟨Z2048,(R Z6652 u64 64),Z2048,Z2048⟩,⟨(R u60 Z2959 60),(R (R (R Z7460 u16 16) u64 64) u80 80),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z581,Z4973,Z581,Z581⟩,⟨(R u60 Z1433 60),(R (R Z5673 u42 42) u106 106),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z6817 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3321,Z7609,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3399,Z7710,(R u65 Z21 65)⟩,⟨(R Z616 u80 80),(R (R Z5014 u42 42) u106 106),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1474 29),(R (R Z5736 u42 42) u106 106),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2324 109),Z6853,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z174,Z3642,(R Z7842 u64 64),Z174⟩,⟨Z1004,Z5181,Z1004,Z1004⟩,⟨(R u88 Z1650 88),Z6152,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2531 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z323 u39 39),Z4735,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R u88 Z1232 88),(R (R Z5365 u39 39) u103 103),(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z1860,Z6436,Z1860,Z1860⟩,⟨(R u120 Z2773 120),(R Z7382 u64 64),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z513,(R (R Z4884 u42 42) u106 106),Z513,Z513⟩,⟨Z1382,Z5557,Z1382,Z1382⟩,⟨(R u109 Z2122 109),Z6738,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7484 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3462,(R Z7740 u64 64),(R u65 Z62 65)⟩,⟨(R Z721 u80 80),(R (R Z5066 u42 42) u106 106),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R (R Z5821 u39 39) u42 42) u103 103) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u106 106),(R Z6873 u64 64),(R Z2381 u106 106),(R Z2381 u106 106)⟩⟩,⟨⟨Z191,Z3756,Z191,Z191⟩,⟨(R u88 Z1026 88),Z5226,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R (R Z1787 u33 33) u39 39),Z6244,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u49 Z2579 49),Z7181,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z354,Z4769,Z354,Z354⟩,⟨(R u29 Z1255 29),(R (R Z5401 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1937,Z6544,Z1937,Z1937⟩,⟨(R u120 Z2868 120),(R (R Z7414 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z543,Z4926,Z543,Z543⟩,⟨Z1405,(R (R Z5601 u42 42) u106 106),Z1405,Z1405⟩,⟨Z2223,Z6772,Z2223,Z2223⟩,⟨(R (R u60 Z3077 60) u64 64),Z7515,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3512,Z7769,(R u1 Z99 1)⟩,⟨(R Z908 u17 17),Z5100,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u93 Z1531 93),Z5996,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6944 u16 16) u80 80),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z263,Z3799,Z263,Z263⟩,⟨(R u93 Z1083 93),Z5272,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1822,(R (R Z6314 u16 16) u80 80),Z1822,Z1822⟩,⟨Z2626,Z7245,Z2626,Z2626⟩⟩,⟨⟨(R u88 Z395 88),Z4801,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1330,(R (R Z5446 u39 39) u103 103),Z1330,Z1330⟩,⟨Z1969,Z6604,Z1969,Z1969⟩,⟨Z2893,(R (R Z7444 u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨Z562,Z4953,Z562,Z562⟩,⟨Z1421,Z5653,Z1421,Z1421⟩,⟨Z2249,Z6799,Z2249,Z2249⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7548,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3591,(R Z7802 u64 64),Z141⟩,⟨Z970,Z5136,Z970,Z970⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6064,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2506 113),(R Z6991 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z290,Z3873,Z290,Z290⟩,⟨Z1146,Z5338,Z1146,Z1146⟩,⟨Z1838,(R (R (R Z6348 u16 16) u64 64) u80 80),Z1838,Z1838⟩,⟨Z2731,Z7310,Z2731,Z2731⟩⟩,⟨⟨Z476,Z4833,Z476,Z476⟩,⟨Z1353,(R (R Z5486 u39 39) u103 103),Z1353,Z1353⟩,⟨(R Z2056 u56 56),Z6668,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R Z2994 u124 124),(R (R Z7465 u16 16) u80 80),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4981,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1442,(R (R Z5682 u39 39) u103 103),Z1442,Z1442⟩,⟨(R u45 Z2297 45),Z6832,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3331,Z7620,Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3422,Z7716,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5023,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1485 93),(R (R Z5762 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2331 45),Z6857,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z178,Z3649,Z178,Z178⟩,⟨(R Z1014 u24 24),Z5197,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1735 u33 33),Z6180,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u113 Z2551 113),Z7085,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z331,(R (R Z4743 u39 39) u103 103),Z331,Z331⟩,⟨(R u120 (R u88 Z1237 88) 120),Z5373,(R u120 (R u88 Z1237 88) 120),(R u120 (R u88 Z1237 88) 120)⟩,⟨Z1867,Z6496,Z1867,Z1867⟩,⟨Z2777,(R (R Z7400 u16 16) u80 80),Z2777,Z2777⟩⟩,⟨⟨Z519,Z4907,Z519,Z519⟩,⟨Z1388,(R (R Z5564 u39 39) u103 103),Z1388,Z1388⟩,⟨Z2191,(R Z6747 u64 64),Z2191,Z2191⟩,⟨(R Z3051 u127 127),(R (R (R Z7488 u16 16) u64 64) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3467,Z7745,(R u65 Z66 65)⟩,⟨(R Z747 u16 16),Z5076,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1502 29),Z5874,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2386 45),(R (R Z6886 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3761,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R (R Z5239 u39 39) u103 103),Z1030,Z1030⟩,⟨Z1799,Z6264,Z1799,Z1799⟩,⟨(R u49 Z2589 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4776 u39 39) u103 103),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1286 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1948,Z6560,Z1948,Z1948⟩,⟨(R u120 (R u88 Z2876 88) 120),(R (R Z7421 u16 16) u80 80),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨Z547,Z4931,Z547,Z547⟩,⟨Z1409,(R (R Z5610 u42 42) u106 106),Z1409,Z1409⟩,⟨Z2230,(R (R Z6782 u16 16) u80 80),Z2230,Z2230⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7519,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3533,Z7774,(R u1 Z103 1)⟩,⟨(R Z931 u81 81),(R (R Z5107 u39 39) u103 103),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1535 93),Z6004,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2472,Z6949,Z2472,Z2472⟩⟩,⟨⟨Z270,Z3813,Z270,Z270⟩,⟨Z1113,(R (R Z5287 u39 39) u103 103),Z1113,Z1113⟩,⟨Z1826,(R (R Z6324 u16 16) u80 80),Z1826,Z1826⟩,⟨(R Z2651 u56 56),Z7278,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u1 Z408 1),Z4808,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1341,(R (R Z5456 u39 39) u103 103),Z1341,Z1341⟩,⟨Z1973,Z6620,Z1973,Z1973⟩,⟨(R u113 Z2921 113),(R (R Z7448 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z567,(R (R Z4959 u42 42) u106 106),Z567,Z567⟩,⟨Z1425,Z5657,Z1425,Z1425⟩,⟨(R u60 Z2261 60),(R Z6805 u64 64),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨(R u120 Z3305 120),Z7552,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z150,Z3615,Z7818,Z150⟩,⟨(R Z984 u81 81),Z5146,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u93 Z1591 93),Z6080,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2512 113),Z7022,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z294,Z3877,Z294,Z294⟩,⟨Z1167,(R (R Z5344 u39 39) u103 103),Z1167,Z1167⟩,⟨Z1848,Z6368,Z1848,Z1848⟩,⟨Z2751,Z7318,Z2751,Z2751⟩⟩,⟨⟨Z488,Z4850,Z488,Z488⟩,⟨Z1357,Z5497,Z1357,Z1357⟩,⟨(R u120 Z2070 120),(R Z6688 u64 64),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2999,(R (R Z7469 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z595,Z4991,Z595,Z595⟩,⟨Z1451,(R (R Z5691 u42 42) u106 106),Z1451,Z1451⟩,⟨(R u45 Z2305 45),(R Z6838 u64 64),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3351,Z7690,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3373,Z7697,(R u1 Z4 1)⟩,⟨Z606,Z5000,Z606,Z606⟩,⟨(R Z1463 u124 124),(R (R Z5718 u42 42) u106 106),(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u109 Z2316 109),Z6843,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z162,Z3620,Z7830,Z162⟩,⟨Z991,Z5159,Z991,Z991⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z6110 u16 16) u80 80),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u49 Z2524 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z299,Z3882,Z299,Z299⟩,⟨(R u88 Z1180 88),Z5353,(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1853,Z6408,Z1853,Z1853⟩,⟨(R u120 Z2762 120),Z7364,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z502,(R (R Z4861 u42 42) u106 106),Z502,Z502⟩,⟨Z1365,Z5526,Z1365,Z1365⟩,⟨(R u120 Z2075 120),(R Z6712 u64 64),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u60 Z3009 60),(R (R Z7474 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,Z7730,(R u1 Z39 1)⟩,⟨Z671,(R (R Z5034 u39 39) u103 103),Z671,Z671⟩,⟨(R u93 Z1490 93),(R (R Z5790 u39 39) u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2339 45),Z6863,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z184,Z3690,Z184,Z184⟩,⟨Z1019,Z5209,Z1019,Z1019⟩,⟨(R (R Z1759 u97 97) u106 106),Z6212,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u113 Z2556 113),Z7093,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z347,Z4752,Z347,Z347⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R Z5382 u39 39) u103 103),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6516,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨(R u63 Z2802 63),(R (R Z7405 u16 16) u80 80),(R u63 Z2802 63),(R u63 Z2802 63)⟩⟩,⟨⟨Z534,Z4915,Z534,Z534⟩,⟨Z1393,(R (R Z5590 u39 39) u103 103),Z1393,Z1393⟩,⟨Z2210,Z6757,Z2210,Z2210⟩,⟨(R u60 Z3061 60),Z7495,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,Z7752,(R u65 Z71 65)⟩,⟨(R Z773 u80 80),Z5082,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1507 29),Z5968,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2412 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3767,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1035,(R (R Z5251 u42 42) u106 106),Z1035,Z1035⟩,⟨(R (R Z1814 u97 97) u103 103),Z6288,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u113 Z2605 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z380,Z4789,Z380,Z380⟩,⟨Z1307,Z5434,Z1307,Z1307⟩,⟨Z1960,Z6580,Z1960,Z1960⟩,⟨(R u120 (R u88 Z2881 88) 120),(R (R Z7437 u16 16) u80 80),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z555,Z4941,Z555,Z555⟩,⟨Z1414,Z5619,Z1414,Z1414⟩,⟨Z2237,(R (R Z6787 u16 16) u80 80),Z2237,Z2237⟩,⟨Z3197,Z7525,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3564,(R Z7781 u64 64),(R u65 Z118 65)⟩,⟨Z941,Z5118,Z941,Z941⟩,⟨(R u29 Z1556 29),Z6020,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2483 u80 80),Z6955,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z282,Z3830,Z282,Z282⟩,⟨(R u88 Z1124 88),Z5315,(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1831,(R (R Z6336 u16 16) u80 80),Z1831,Z1831⟩,⟨(R Z2678 u124 124),(R (R Z7300 u16 16) u80 80),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4819 u42 42) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1346,Z5468,Z1346,Z1346⟩,⟨Z2041,Z6640,Z2041,Z2041⟩,⟨Z2946,(R (R Z7455 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z575,Z4970,Z575,Z575⟩,⟨Z1430,Z5666,Z1430,Z1430⟩,⟨Z2286,Z6812,Z2286,Z2286⟩,⟨Z3318,Z7603,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3394,Z7705,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z613 u80 80),Z5006,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1469 29),(R (R Z5727 u39 39) u103 103),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2320 109),Z6849,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z166,Z3637,(R Z7836 u64 64),Z166⟩,⟨Z998,(R (R Z5170 u39 39) u103 103),Z998,Z998⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z6136,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2528 49),(R (R Z7075 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z314,Z3886,Z314,Z314⟩,⟨(R u88 Z1228 88),Z5358,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z1857,Z6424,Z1857,Z1857⟩,⟨Z2769,Z7375,Z2769,Z2769⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R (R Z4876 u39 39) u42 42) u103 103) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1376,(R (R Z5543 u39 39) u103 103),Z1376,Z1376⟩,⟨(R u45 Z2095 45),Z6725,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3041,(R (R Z7480 u16 16) u80 80),Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3456,Z7734,(R u1 Z43 1)⟩,⟨(R Z718 u80 80),Z5045,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1494 93),Z5805,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2363 109),Z6869,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z188,Z3722,Z188,Z188⟩,⟨Z1023,(R (R Z5215 u42 42) u106 106),Z1023,Z1023⟩,⟨(R (R Z1763 u97 97) u106 106),(R Z6232 u64 64),(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨Z2575,(R (R Z7173 u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4760 u39 39) u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (R Z5392 u39 39) u103 103),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1924,(R Z6532 u64 64),Z1924,Z1924⟩,⟨(R u120 Z2820 120),(R (R Z7409 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z539,Z4923,Z539,Z539⟩,⟨Z1400,Z5598,Z1400,Z1400⟩,⟨Z2219,Z6768,Z2219,Z2219⟩,⟨(R u60 Z3068 60),(R Z7500 u64 64),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3503,(R Z7758 u64 64),(R u1 Z90 1)⟩,⟨Z894,(R (R Z5094 u39 39) u103 103),Z894,Z894⟩,⟨(R u93 Z1527 93),Z5980,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2456 u64 64),(R (R Z6940 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z256,Z3774,Z256,Z256⟩,⟨(R u93 Z1076 93),Z5266,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1819,(R (R Z6308 u16 16) u80 80),Z1819,Z1819⟩,⟨(R u113 Z2615 113),Z7209,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u88 Z389 88),Z4794,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1323,Z5441,Z1323,Z1323⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,⟨(R u120 (R u88 Z2885 88) 120),(R (R Z7441 u16 16) u80 80),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z559,Z4947,Z559,Z559⟩,⟨Z1418,(R (R Z5630 u39 39) u103 103),Z1418,Z1418⟩,⟨Z2241,(R (R (R Z6792 u16 16) u64 64) u80 80),Z2241,Z2241⟩,⟨Z3208,Z7537,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3575,Z7797,(R u65 Z128 65)⟩,⟨(R Z962 u17 17),(R (R Z5130 u39 39) u103 103),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u63 (R u29 Z1566 29) 63),(R (R Z6042 u16 16) u80 80),(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R Z2487 u80 80),Z6986,(R Z2487 u80 80),(R Z2487 u80 80)⟩⟩,⟨⟨Z287,Z3864,Z287,Z287⟩,⟨(R u88 Z1135 88),(R (R Z5320 u42 42) u106 106),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1835,(R (R Z6342 u16 16) u80 80),Z1835,Z1835⟩,⟨(R u113 Z2714 113),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z460,Z4829,Z460,Z460⟩,⟨Z1350,Z5479,Z1350,Z1350⟩,⟨(R (R Z2051 u39 39) u56 56),Z6656,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2979,(R (R Z7461 u16 16) u80 80),Z2979,Z2979⟩⟩,⟨⟨Z585,Z4977,Z585,Z585⟩,⟨Z1434,Z5674,Z1434,Z1434⟩,⟨(R (R Z2292 u106 106) u124 124),Z6829,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3323,Z7612,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3408,(R Z7711 u64 64),(R u65 Z24 65)⟩,⟨(R Z617 u80 80),Z5019,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1477 29),(R (R Z5753 u39 39) u103 103),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2325 109),Z6854,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z175,Z3644,(R Z7852 u64 64),Z175⟩,⟨Z1005,Z5193,Z1005,Z1005⟩,⟨(R Z1655 u80 80),Z6160,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2532 49),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4736,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R Z5366 u42 42) u106 106),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,⟨Z1862,Z6440,Z1862,Z1862⟩,⟨(R u120 Z2774 120),Z7383,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z515,(R (R Z4887 u42 42) u106 106),Z515,Z515⟩,⟨Z1383,(R (R (R (R Z5559 u39 39) u42 42) u103 103) u106 106),Z1383,Z1383⟩,⟨(R u109 Z2128 109),Z6739,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R (R Z7485 u16 16) u64 64) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3463,Z7741,(R u65 Z63 65)⟩,⟨Z722,Z5071,Z722,Z722⟩,⟨(R u93 Z1499 93),(R (R Z5826 u39 39) u103 103),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2382,Z6875,Z2382,Z2382⟩⟩,⟨⟨Z192,Z3758,Z192,Z192⟩,⟨(R u88 Z1027 88),(R (R Z5227 u39 39) u103 103),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R Z1788 u33 33) u39 39),Z6252,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u49 Z2586 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z357,Z4771,Z357,Z357⟩,⟨(R u29 Z1267 29),Z5418,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z1940,Z6548,Z1940,Z1940⟩,⟨(R u120 (R u88 Z2873 88) 120),(R (R Z7415 u16 16) u80 80),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨Z544,Z4928,Z544,Z544⟩,⟨Z1406,Z5603,Z1406,Z1406⟩,⟨Z2224,Z6774,Z2224,Z2224⟩,⟨(R (R u60 Z3078 60) u64 64),Z7516,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3527,Z7770,(R u1 Z100 1)⟩,⟨Z920,Z5102,Z920,Z920⟩,⟨(R u93 Z1532 93),Z5998,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨Z266,Z3800,Z266,Z266⟩,⟨(R Z1091 u81 81),(R (R Z5277 u39 39) u103 103),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1823,(R (R Z6316 u16 16) u80 80),Z1823,Z1823⟩,⟨Z2628,Z7258,Z2628,Z2628⟩⟩,⟨⟨(R u88 Z398 88),Z4802,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1333,(R (R Z5447 u42 42) u106 106),Z1333,Z1333⟩,⟨Z1970,Z6606,Z1970,Z1970⟩,⟨(R u49 Z2895 49),(R (R Z7445 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z563,Z4954,Z563,Z563⟩,⟨(R u60 Z1422 60),Z5654,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u60 Z2250 60),Z6800,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7549,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z146,Z3595,Z7803,Z146⟩,⟨Z979,Z5139,Z979,Z979⟩,⟨(R u93 Z1580 93),Z6068,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2507 113),Z7001,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1148,Z5340,Z1148,Z1148⟩,⟨Z1845,Z6352,Z1845,Z1845⟩,⟨Z2734,Z7311,Z2734,Z2734⟩⟩,⟨⟨Z480,Z4838,Z480,Z480⟩,⟨Z1354,(R (R Z5488 u42 42) u106 106),Z1354,Z1354⟩,⟨Z2067,(R Z6672 u64 64),Z2067,Z2067⟩,⟨(R (R Z2995 u106 106) u124 124),(R (R Z7466 u16 16) u80 80),(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4983 u39 39) u103 103),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1444,(R (R Z5685 u39 39) u103 103),Z1444,Z1444⟩,⟨(R u45 Z2298 45),Z6833,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3333,(R Z7622 u64 64),Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3424,Z7718,Z35⟩,⟨(R u109 (R u93 Z654 93) 109),Z5027,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1486 93),(R (R Z5763 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2332 45),Z6858,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z180,Z3651,Z180,Z180⟩,⟨(R Z1015 u24 24),Z5198,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R (R Z1736 u33 33) u42 42),Z6184,(R (R Z1736 u33 33) u42 42),(R (R Z1736 u33 33) u42 42)⟩,⟨(R u113 Z2552 113),Z7086,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z332,(R (R Z4744 u42 42) u106 106),Z332,Z332⟩,⟨(R u88 Z1238 88),(R (R Z5374 u39 39) u103 103),(R u88 Z1238 88),(R u88 Z1238 88)⟩,⟨Z1868,Z6500,Z1868,Z1868⟩,⟨Z2778,(R (R Z7401 u16 16) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z522,Z4910,Z522,Z522⟩,⟨Z1389,(R (R Z5566 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2197,Z6748,Z2197,Z2197⟩,⟨(R u60 Z3054 60),Z7490,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3488,Z7746,(R u65 Z67 65)⟩,⟨(R Z748 u16 16),Z5077,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1503 29),Z5956,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u63 (R u45 Z2394 45) 63),Z6903,(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩⟩,⟨⟨(R u65 Z221 65),Z3762,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1031,(R (R Z5240 u42 42) u106 106),Z1031,Z1031⟩,⟨Z1800,Z6268,Z1800,Z1800⟩,⟨(R u49 Z2590 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4777 u42 42) u106 106),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1292 93),Z5425,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1951,Z6564,Z1951,Z1951⟩,⟨(R u120 Z2877 120),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨Z1410,Z5612,Z1410,Z1410⟩,⟨Z2232,(R (R Z6783 u16 16) u80 80),Z2232,Z2232⟩,⟨Z3158,Z7520,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R Z7775 u64 64),(R u1 Z104 1)⟩,⟨(R Z932 u81 81),(R (R Z5108 u42 42) u106 106),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1536 93),Z6006,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2473,Z6950,Z2473,Z2473⟩⟩,⟨⟨Z275,Z3816,Z275,Z275⟩,⟨Z1114,(R (R Z5290 u39 39) u103 103),Z1114,Z1114⟩,⟨Z1827,(R (R Z6326 u16 16) u80 80),Z1827,Z1827⟩,⟨(R u120 Z2660 120),(R (R Z7293 u16 16) u80 80),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4811,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1342,Z5459,Z1342,Z1342⟩,⟨Z1974,Z6624,Z1974,Z1974⟩,⟨(R u113 Z2927 113),(R (R Z7451 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z568,Z4960,Z568,Z568⟩,⟨(R u60 Z1426 60),Z5658,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 Z2262 60),Z6807,(R u60 Z2262 60),(R u60 Z2262 60)⟩,⟨Z3306,Z7554,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z158,Z3616,Z7820,Z158⟩,⟨(R Z985 u81 81),(R (R Z5149 u39 39) u103 103),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u93 Z1593 93),Z6084,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2515 113),Z7039,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z295,Z3878,Z295,Z295⟩,⟨(R Z1169 u24 24),(R (R Z5345 u42 42) u106 106),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1849,Z6384,Z1849,Z1849⟩,⟨Z2752,Z7323,Z2752,Z2752⟩⟩,⟨⟨Z491,(R (R Z4851 u39 39) u103 103),Z491,Z491⟩,⟨Z1358,Z5512,Z1358,Z1358⟩,⟨Z2071,Z6692,Z2071,Z2071⟩,⟨(R u63 (R u60 Z3000 60) 63),(R (R Z7470 u16 16) u80 80),(R u63 (R u60 Z3000 60) 63),(R u63 (R u60 Z3000 60) 63)⟩⟩,⟨⟨Z599,Z4993,Z599,Z599⟩,⟨Z1453,Z5693,Z1453,Z1453⟩,⟨(R (R u45 Z2312 45) u61 61),Z6839,(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,Z7699,(R u1 Z5 1)⟩,⟨Z607,Z5003,Z607,Z607⟩,⟨(R Z1464 u124 124),Z5723,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u109 Z2317 109),Z6845,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z163,Z3632,(R Z7831 u64 64),Z163⟩,⟨Z992,Z5163,Z992,Z992⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z6112 u16 16) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z300,Z3883,Z300,Z300⟩,⟨(R u88 Z1181 88),Z5354,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1854,Z6412,Z1854,Z1854⟩,⟨(R u120 Z2763 120),Z7370,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4868 u39 39) u103 103),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1368,Z5533,Z1368,Z1368⟩,⟨(R u120 Z2076 120),(R (R Z6716 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u63 Z3011 63),(R (R Z7476 u16 16) u80 80),(R u63 Z3011 63),(R u63 Z3011 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z7731 u64 64),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),(R (R Z5036 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1491 93),(R (R Z5794 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2357 109),Z6864,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z185,Z3691,Z185,Z185⟩,⟨(R u88 Z1020 88),Z5210,(R u88 Z1020 88),(R u88 Z1020 88)⟩,⟨(R (R Z1760 u97 97) u106 106),Z6216,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u113 Z2557 113),Z7153,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4754,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u88 Z1244 88),(R (R Z5383 u42 42) u106 106),(R u88 Z1244 88),(R u88 Z1244 88)⟩,⟨(R u109 Z1905 109),Z6520,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u63 Z2805 63),(R (R Z7406 u16 16) u80 80),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨Z535,Z4919,Z535,Z535⟩,⟨Z1394,(R (R Z5591 u42 42) u106 106),Z1394,Z1394⟩,⟨Z2212,Z6759,Z2212,Z2212⟩,⟨(R u60 Z3062 60),Z7496,(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩⟩,⟨⟨⟨Z87,Z3498,(R Z7753 u64 64),Z87⟩,⟨(R Z774 u80 80),Z5086,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5970 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2421 109),(R (R Z6937 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z244,Z3769,Z244,Z244⟩,⟨Z1039,Z5259,Z1039,Z1039⟩,⟨(R Z1815 u97 97),(R (R Z6294 u16 16) u80 80),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2612 113),(R (R (R Z7201 u16 16) u64 64) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u88 Z382 88),Z4790,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1315,(R (R Z5435 u39 39) u103 103),Z1315,Z1315⟩,⟨Z1961,Z6584,Z1961,Z1961⟩,⟨(R u120 (R u88 Z2882 88) 120),(R (R Z7438 u16 16) u80 80),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z556,Z4942,Z556,Z556⟩,⟨Z1415,(R (R (R (R Z5625 u39 39) u42 42) u103 103) u106 106),Z1415,Z1415⟩,⟨Z2238,(R (R Z6788 u16 16) u80 80),Z2238,Z2238⟩,⟨Z3205,Z7529,Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3566,Z7784,(R u65 Z125 65)⟩,⟨(R Z958 u17 17),(R (R Z5119 u39 39) u103 103),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R u63 (R u29 Z1557 29) 63),Z6024,(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R Z2484 u80 80),(R Z6958 u64 64),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z284,Z3854,Z284,Z284⟩,⟨(R u88 Z1132 88),Z5316,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1832,(R (R Z6338 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u49 Z2682 49),(R (R Z7301 u16 16) u80 80),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4824,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5471,Z1347,Z1347⟩,⟨Z2043,Z6644,Z2043,Z2043⟩,⟨(R u60 Z2947 60),(R (R Z7456 u16 16) u80 80),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z579,(R (R Z4971 u39 39) u103 103),Z579,Z579⟩,⟨(R u60 Z1431 60),Z5667,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6813,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3319,Z7606,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3395,Z7706,(R u65 Z19 65)⟩,⟨(R Z614 u80 80),Z5010,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1470 29),(R (R Z5730 u39 39) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2322 109),Z6850,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z167,Z3639,Z7840,Z167⟩,⟨Z999,(R (R Z5172 u42 42) u106 106),Z999,Z999⟩,⟨(R u88 Z1637 88),Z6140,(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u49 Z2529 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z317,Z4733,Z317,Z317⟩,⟨(R u88 Z1229 88),Z5361,(R u88 Z1229 88),(R u88 Z1229 88)⟩,⟨Z1858,Z6428,Z1858,Z1858⟩,⟨(R u120 Z2771 120),Z7377,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z4877 u39 39) u103 103),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1378,(R (R Z5551 u39 39) u103 103),Z1378,Z1378⟩,⟨(R (R Z2107 u33 33) u42 42),Z6726,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,⟨Z3045,(R (R Z7481 u16 16) u80 80),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3458,Z7735,(R u1 Z44 1)⟩,⟨(R Z719 u80 80),Z5058,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1495 93),(R (R (R (R Z5817 u39 39) u42 42) u103 103) u106 106),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2364 109),Z6871,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z189,Z3733,Z189,Z189⟩,⟨Z1024,Z5220,Z1024,Z1024⟩,⟨Z1765,(R (R Z6234 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u49 Z2576 49),Z7177,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4761 u42 42) u106 106),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u88 Z1248 88),(R (R Z5395 u39 39) u103 103),(R u88 Z1248 88),(R u88 Z1248 88)⟩,⟨Z1927,Z6536,Z1927,Z1927⟩,⟨(R (R Z2839 u103 103) u127 127),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z541,Z4924,Z541,Z541⟩,⟨Z1401,Z5599,Z1401,Z1401⟩,⟨Z2220,Z6770,Z2220,Z2220⟩,⟨(R u60 Z3072 60),Z7512,(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3505,(R Z7762 u64 64),(R u1 Z91 1)⟩,⟨(R Z906 u17 17),(R (R Z5095 u42 42) u106 106),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1529 93),Z5988,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6941 u16 16) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z261,Z3793,Z261,Z261⟩,⟨(R u93 Z1077 93),(R (R Z5269 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1820,(R (R Z6310 u16 16) u80 80),Z1820,Z1820⟩,⟨(R u113 Z2616 113),Z7240,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u88 Z391 88),Z4797,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1327,Z5443,Z1327,Z1327⟩,⟨Z1967,(R Z6600 u64 64),Z1967,Z1967⟩,⟨(R u120 (R u88 Z2886 88) 120),(R (R Z7442 u16 16) u80 80),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z560,Z4950,Z560,Z560⟩,⟨Z1419,(R (R Z5633 u42 42) u106 106),Z1419,Z1419⟩,⟨Z2242,Z6793,Z2242,Z2242⟩,⟨Z3209,Z7546,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3585,Z7798,(R u65 Z129 65)⟩,⟨Z967,(R (R Z5131 u42 42) u106 106),Z967,Z967⟩,⟨(R u29 Z1567 29),(R (R Z6044 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6987,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z288,Z3866,Z288,Z288⟩,⟨(R u88 Z1137 88),Z5325,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1836,(R (R Z6344 u16 16) u80 80),Z1836,Z1836⟩,⟨(R u113 Z2719 113),Z7307,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z465,(R (R Z4830 u39 39) u103 103),Z465,Z465⟩,⟨Z1351,(R (R (R (R Z5481 u39 39) u42 42) u103 103) u106 106),Z1351,Z1351⟩,⟨(R (R Z2053 u39 39) u56 56),Z6660,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2990,(R (R Z7462 u16 16) u80 80),Z2990,Z2990⟩⟩,⟨⟨(R Z587 u16 16),Z4979,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1440,(R (R (R (R Z5680 u39 39) u42 42) u103 103) u106 106),Z1440,Z1440⟩,⟨(R Z2293 u124 124),Z6830,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3325,Z7613,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7712,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5021 u39 39) u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5754 u42 42) u106 106),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2328 109),(R Z6855 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z176,Z3645,Z176,Z176⟩,⟨Z1009,Z5195,Z1009,Z1009⟩,⟨Z1712,(R (R Z6174 u16 16) u80 80),Z1712,Z1712⟩,⟨(R u113 Z2549 113),Z7082,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z328,Z4738,Z328,Z328⟩,⟨(R u88 Z1235 88),Z5367,(R u88 Z1235 88),(R u88 Z1235 88)⟩,⟨Z1865,Z6444,Z1865,Z1865⟩,⟨(R u120 Z2775 120),Z7386,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z517,Z4904,Z517,Z517⟩,⟨Z1384,(R (R Z5560 u39 39) u103 103),Z1384,Z1384⟩,⟨(R (R Z2133 u97 97) u106 106),Z6741,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R Z3049 u124 124),(R (R Z7486 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3464,Z7742,(R u65 Z64 65)⟩,⟨Z724,Z5073,Z724,Z724⟩,⟨Z1500,(R (R Z5841 u42 42) u106 106),Z1500,Z1500⟩,⟨(R u45 Z2383 45),(R Z6877 u64 64),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z193,Z3759,Z193,Z193⟩,⟨(R u88 Z1028 88),(R (R Z5228 u42 42) u106 106),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R Z1789 u33 33),Z6256,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u49 Z2587 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z360,Z4773,Z360,Z360⟩,⟨(R Z1278 u17 17),Z5419,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z1941,Z6552,Z1941,Z1941⟩,⟨(R u120 Z2874 120),(R (R Z7416 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z545,(R (R Z4929 u39 39) u103 103),Z545,Z545⟩,⟨Z1407,Z5606,Z1407,Z1407⟩,⟨Z2225,(R (R Z6779 u16 16) u80 80),Z2225,Z2225⟩,⟨(R u109 (R u93 Z3141 93) 109),Z7517,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3528,Z7771,(R u1 Z101 1)⟩,⟨Z923,Z5103,Z923,Z923⟩,⟨(R u93 Z1533 93),Z6000,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2466,Z6946,Z2466,Z2466⟩⟩,⟨⟨Z267,Z3810,Z267,Z267⟩,⟨Z1095,(R (R Z5278 u42 42) u106 106),Z1095,Z1095⟩,⟨Z1824,(R (R Z6318 u16 16) u80 80),Z1824,Z1824⟩,⟨(R u60 Z2637 60),Z7267,(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4805 u39 39) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1335,Z5448,Z1335,Z1335⟩,⟨Z1971,Z6608,Z1971,Z1971⟩,⟨(R u49 Z2901 49),(R (R Z7446 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨Z564,Z4955,Z564,Z564⟩,⟨(R u60 Z1423 60),(R (R Z5655 u39 39) u103 103),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2252 60),Z6801,(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7550,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩⟩,⟨⟨⟨Z147,Z3613,Z7806,Z147⟩,⟨Z980,(R (R Z5140 u39 39) u103 103),Z980,Z980⟩,⟨(R u93 Z1582 93),Z6074,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2508 113),Z7010,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z292,Z3875,Z292,Z292⟩,⟨Z1161,Z5341,Z1161,Z1161⟩,⟨Z1846,Z6360,Z1846,Z1846⟩,⟨Z2742,Z7313,Z2742,Z2742⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4841 u39 39) u103 103),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1355,(R (R Z5489 u42 42) u106 106),Z1355,Z1355⟩,⟨(R u120 Z2068 120),Z6676,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7467 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z593,(R (R Z4984 u42 42) u106 106),Z593,Z593⟩,⟨Z1445,(R (R Z5687 u42 42) u106 106),Z1445,Z1445⟩,⟨(R u45 Z2301 45),Z6834,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3337,Z7688,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3427,Z7720,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R (R (R Z5029 u39 39) u42 42) u103 103) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1487 93),(R (R Z5766 u39 39) u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2333 45),Z6860,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z181,Z3665,Z181,Z181⟩,⟨(R u88 Z1016 88),(R (R Z5200 u39 39) u103 103),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R (R Z1737 u33 33) u42 42),Z6192,(R (R Z1737 u33 33) u42 42),(R (R Z1737 u33 33) u42 42)⟩,⟨(R u113 Z2553 113),Z7088,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z334,Z4745,Z334,Z334⟩,⟨(R u88 Z1239 88),(R (R Z5375 u42 42) u106 106),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨Z1869,Z6504,Z1869,Z1869⟩,⟨Z2780,(R (R Z7402 u16 16) u80 80),Z2780,Z2780⟩⟩,⟨⟨Z524,Z4912,Z524,Z524⟩,⟨Z1390,(R (R Z5567 u42 42) u106 106),Z1390,Z1390⟩,⟨Z2198,(R (R Z6749 u16 16) u80 80),Z2198,Z2198⟩,⟨(R u60 Z3055 60),Z7491,(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3489,(R Z7747 u64 64),(R u65 Z68 65)⟩,⟨Z750,Z5079,Z750,Z750⟩,⟨(R u29 Z1504 29),Z5958,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2395 45),Z6924,(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3763,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1032 88),Z5245,(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨Z1801,Z6272,Z1801,Z1801⟩,⟨(R u49 Z2591 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4782,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1293 93),Z5429,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1954,(R Z6568 u64 64),Z1954,Z1954⟩,⟨(R u120 Z2878 120),(R (R Z7434 u16 16) u80 80),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z550,Z4937,Z550,Z550⟩,⟨Z1411,Z5615,Z1411,Z1411⟩,⟨Z2233,(R (R Z6784 u16 16) u80 80),Z2233,Z2233⟩,⟨(R (R Z3181 u61 61) u64 64),(R Z7521 u64 64),(R (R Z3181 u61 61) u64 64),(R (R Z3181 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3538,Z7776,(R u65 Z115 65)⟩,⟨(R Z933 u81 81),Z5113,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1553,Z6008,Z1553,Z1553⟩,⟨Z2475,Z6952,Z2475,Z2475⟩⟩,⟨⟨Z276,Z3818,Z276,Z276⟩,⟨(R Z1116 u24 24),(R (R Z5292 u42 42) u106 106),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1828,(R (R Z6328 u16 16) u80 80),Z1828,Z1828⟩,⟨(R u120 Z2661 120),(R (R Z7294 u16 16) u80 80),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z429,Z4815,Z429,Z429⟩,⟨Z1343,Z5462,Z1343,Z1343⟩,⟨Z1975,Z6630,Z1975,Z1975⟩,⟨(R u113 Z2928 113),(R (R (R Z7452 u16 16) u64 64) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z569,Z4964,Z569,Z569⟩,⟨Z1427,Z5661,Z1427,Z1427⟩,⟨Z2273,Z6809,Z2273,Z2273⟩,⟨(R u120 Z3310 120),Z7555,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z159,Z3617,Z7821,Z159⟩,⟨(R Z986 u81 81),(R (R Z5150 u42 42) u106 106),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1604 u127 127),Z6092,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7053 u16 16) u80 80),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z296,Z3879,Z296,Z296⟩,⟨(R Z1172 u24 24),Z5346,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1850,Z6388,Z1850,Z1850⟩,⟨Z2754,Z7345,Z2754,Z2754⟩⟩,⟨⟨Z496,(R (R Z4852 u42 42) u106 106),Z496,Z496⟩,⟨Z1359,(R (R Z5513 u39 39) u103 103),Z1359,Z1359⟩,⟨(R u120 Z2072 120),Z6696,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u63 (R u60 Z3004 60) 63),(R (R Z7471 u16 16) u80 80),(R u63 (R u60 Z3004 60) 63),(R u63 (R u60 Z3004 60) 63)⟩⟩,⟨⟨Z600,(R (R Z4994 u39 39) u103 103),Z600,Z600⟩,⟨Z1460,(R (R Z5709 u39 39) u103 103),Z1460,Z1460⟩,⟨(R u109 Z2313 109),Z6840,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3355,Z7692,Z3355,Z3355⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,Z7703,(R u1 Z9 1)⟩,⟨Z611,(R (R Z5004 u39 39) u103 103),Z611,Z611⟩,⟨(R Z1465 u124 124),(R (R (R (R Z5725 u39 39) u42 42) u103 103) u106 106),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2318 109),(R Z6847 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z164,Z3633,(R Z7832 u64 64),Z164⟩,⟨Z993,(R (R (R (R Z5165 u39 39) u42 42) u103 103) u106 106),Z993,Z993⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z6120,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z303,Z3884,Z303,Z303⟩,⟨(R u88 Z1184 88),(R (R Z5355 u39 39) u103 103),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1855,Z6416,Z1855,Z1855⟩,⟨(R u120 Z2764 120),Z7372,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z508 u106 106),(R (R Z4869 u42 42) u106 106),(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1369,(R (R Z5534 u39 39) u103 103),Z1369,Z1369⟩,⟨(R Z2078 u103 103),Z6720,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u63 Z3012 63),(R (R Z7477 u16 16) u80 80),(R u63 Z3012 63),(R u63 Z3012 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3452,(R Z7732 u64 64),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),(R (R Z5040 u42 42) u106 106),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1492 93),(R (R Z5796 u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2358 109),Z6867,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z186,Z3703,Z186,Z186⟩,⟨(R u88 Z1021 88),Z5211,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R Z1761 u97 97),Z6224,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2558 113),(R Z7157 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4758,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R (R (R Z5390 u39 39) u42 42) u103 103) u106 106),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,⟨(R u109 Z1906 109),Z6524,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R Z7407 u16 16) u80 80),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z536,Z4921,Z536,Z536⟩,⟨Z1395,Z5593,Z1395,Z1395⟩,⟨Z2217,(R (R Z6764 u16 16) u80 80),Z2217,Z2217⟩,⟨(R u60 Z3066 60),Z7498,(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩⟩,⟨⟨⟨Z88,Z3500,Z7754,Z88⟩,⟨Z776,Z5088,Z776,Z776⟩,⟨(R u29 Z1509 29),(R (R Z5972 u16 16) u80 80),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2435,(R (R Z6938 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z247,Z3771,Z247,Z247⟩,⟨(R u29 Z1044 29),(R (R Z5260 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6296 u16 16) u80 80),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u113 Z2613 113),Z7205,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4791 u39 39) u103 103),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1321,(R (R Z5436 u42 42) u106 106),Z1321,Z1321⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,⟨(R u120 Z2883 120),(R (R Z7439 u16 16) u80 80),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z557,(R (R Z4944 u39 39) u103 103),Z557,Z557⟩,⟨Z1416,(R (R Z5626 u39 39) u103 103),Z1416,Z1416⟩,⟨Z2239,(R (R Z6790 u16 16) u80 80),Z2239,Z2239⟩,⟨Z3206,Z7532,Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3572,Z7785,(R u65 Z126 65)⟩,⟨(R Z959 u17 17),Z5125,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u29 Z1564 29),(R Z6028 u64 64),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2485 u80 80),Z6982,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z285,Z3860,Z285,Z285⟩,⟨(R u88 Z1133 88),Z5317,(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1833,(R (R Z6340 u16 16) u80 80),Z1833,Z1833⟩,⟨(R u49 Z2694 49),(R (R Z7302 u16 16) u80 80),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z455,Z4827,Z455,Z455⟩,⟨Z1348,(R (R Z5473 u39 39) u103 103),Z1348,Z1348⟩,⟨Z2045,Z6648,Z2045,Z2045⟩,⟨(R u60 Z2957 60),(R (R Z7459 u16 16) u80 80),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z580,(R (R Z4972 u42 42) u106 106),Z580,Z580⟩,⟨(R u60 Z1432 60),(R (R Z5672 u39 39) u103 103),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R Z2290 u106 106),Z6815,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3320,Z7607,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3397,Z7707,(R u65 Z20 65)⟩,⟨Z615,(R (R Z5013 u39 39) u103 103),Z615,Z615⟩,⟨(R u29 Z1473 29),(R (R Z5732 u42 42) u106 106),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2323 109),Z6851,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z172,Z3641,(R Z7841 u64 64),Z172⟩,⟨Z1003,(R (R Z5176 u42 42) u106 106),Z1003,Z1003⟩,⟨Z1645,Z6148,Z1645,Z1645⟩,⟨(R u49 Z2530 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z322 u39 39),Z4734,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R u120 (R u88 Z1231 88) 120),Z5364,(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,⟨Z1859,Z6432,Z1859,Z1859⟩,⟨(R u120 Z2772 120),Z7378,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z512,(R (R Z4881 u39 39) u103 103),Z512,Z512⟩,⟨Z1380,(R (R Z5552 u42 42) u106 106),Z1380,Z1380⟩,⟨(R u109 Z2121 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R (R Z7482 u16 16) u64 64) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3460,Z7738,(R u1 Z45 1)⟩,⟨(R Z720 u80 80),(R (R Z5065 u39 39) u103 103),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1497 93),(R (R (R (R Z5818 u39 39) u42 42) u103 103) u106 106),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2365 109),Z6872,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z190,Z3735,Z190,Z190⟩,⟨Z1025,Z5223,Z1025,Z1025⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z6236 u16 16) u80 80),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u49 Z2578 49),Z7180,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z353,Z4768,Z353,Z353⟩,⟨Z1254,(R (R Z5398 u42 42) u106 106),Z1254,Z1254⟩,⟨Z1936,Z6540,Z1936,Z1936⟩,⟨(R u120 Z2867 120),(R (R Z7412 u16 16) u80 80),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z542,Z4925,Z542,Z542⟩,⟨Z1403,(R (R Z5600 u39 39) u103 103),Z1403,Z1403⟩,⟨Z2222,Z6771,Z2222,Z2222⟩,⟨(R (R u60 Z3075 60) u64 64),Z7513,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3506,(R Z7768 u64 64),(R u1 Z92 1)⟩,⟨(R Z907 u17 17),Z5096,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1530 93),Z5992,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6943 u16 16) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z262,Z3794,Z262,Z262⟩,⟨(R u93 Z1082 93),(R (R Z5270 u42 42) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1821,(R (R Z6312 u16 16) u80 80),Z1821,Z1821⟩,⟨(R u113 Z2617 113),Z7241,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z392,Z4799,Z392,Z392⟩,⟨Z1329,Z5444,Z1329,Z1329⟩,⟨Z1968,Z6602,Z1968,Z1968⟩,⟨(R u120 Z2887 120),(R (R (R Z7443 u16 16) u64 64) u80 80),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z561,Z4952,Z561,Z561⟩,⟨(R u60 Z1420 60),(R (R Z5636 u42 42) u106 106),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 Z2248 60),Z6795,(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u63 Z3229 63),Z7547,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3589,Z7801,(R u65 Z130 65)⟩,⟨Z969,Z5132,Z969,Z969⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6052,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6990,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z289,Z3868,Z289,Z289⟩,⟨Z1140,(R (R Z5332 u39 39) u103 103),Z1140,Z1140⟩,⟨Z1837,(R (R (R Z6346 u16 16) u64 64) u80 80),Z1837,Z1837⟩,⟨(R u113 Z2726 113),Z7309,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z471,(R (R Z4831 u42 42) u106 106),Z471,Z471⟩,⟨Z1352,(R (R Z5482 u39 39) u103 103),Z1352,Z1352⟩,⟨(R (R Z2055 u39 39) u56 56),Z6664,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R (R Z2993 u106 106) u124 124),(R (R Z7463 u16 16) u80 80),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4980,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1441,(R (R Z5681 u39 39) u103 103),Z1441,Z1441⟩,⟨(R (R Z2294 u106 106) u124 124),Z6831,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3327,Z7618,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z7715,(R u65 Z28 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z5022 u42 42) u106 106),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1484 93),(R (R (R (R Z5761 u39 39) u42 42) u103 103) u106 106),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2329,Z6856,Z2329,Z2329⟩⟩,⟨⟨Z177,Z3647,Z177,Z177⟩,⟨(R Z1011 u24 24),Z5196,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R (R Z1733 u33 33) u42 42),(R (R Z6176 u16 16) u80 80),(R (R Z1733 u33 33) u42 42),(R (R Z1733 u33 33) u42 42)⟩,⟨(R u113 Z2550 113),Z7084,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z329,Z4739,Z329,Z329⟩,⟨(R u120 (R u88 Z1236 88) 120),Z5368,(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,⟨Z1866,(R Z6448 u64 64),Z1866,Z1866⟩,⟨(R u120 Z2776 120),(R (R Z7398 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z518,Z4906,Z518,Z518⟩,⟨Z1385,(R (R Z5561 u39 39) u103 103),Z1385,Z1385⟩,⟨Z2189,Z6742,Z2189,Z2189⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R (R Z7487 u16 16) u64 64) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7743,(R u65 Z65 65)⟩,⟨(R Z746 u16 16),Z5074,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1501 29),(R (R Z5845 u42 42) u106 106),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u63 (R u45 Z2385 45) 63),Z6881,(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩⟩,⟨⟨Z194,Z3760,Z194,Z194⟩,⟨Z1029,Z5233,Z1029,Z1029⟩,⟨(R (R Z1791 u33 33) u39 39),Z6260,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u49 Z2588 49),(R (R Z7193 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z366,Z4775,Z366,Z366⟩,⟨(R u93 Z1281 93),Z5422,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1943,Z6556,Z1943,Z1943⟩,⟨(R u120 (R u88 Z2875 88) 120),(R (R Z7417 u16 16) u80 80),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨Z546,(R (R Z4930 u42 42) u106 106),Z546,Z546⟩,⟨Z1408,(R (R Z5609 u39 39) u103 103),Z1408,Z1408⟩,⟨Z2229,(R (R Z6780 u16 16) u80 80),Z2229,Z2229⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7518,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3531,Z7773,(R u1 Z102 1)⟩,⟨(R Z930 u81 81),Z5106,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1534 93),Z6002,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2467,Z6948,Z2467,Z2467⟩⟩,⟨⟨Z269,Z3811,Z269,Z269⟩,⟨Z1102,(R (R (R (R Z5285 u39 39) u42 42) u103 103) u106 106),Z1102,Z1102⟩,⟨Z1825,(R (R Z6320 u16 16) u80 80),Z1825,Z1825⟩,⟨(R u60 Z2648 60),Z7273,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z406,(R (R Z4806 u42 42) u106 106),Z406,Z406⟩,⟨Z1336,Z5455,Z1336,Z1336⟩,⟨Z1972,Z6616,Z1972,Z1972⟩,⟨(R u49 Z2908 49),(R (R Z7447 u16 16) u80 80),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z565,(R (R Z4958 u39 39) u103 103),Z565,Z565⟩,⟨Z1424,(R (R Z5656 u42 42) u106 106),Z1424,Z1424⟩,⟨(R u60 Z2259 60),Z6803,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨(R u120 Z3304 120),(R Z7551 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z148,Z3614,(R Z7807 u64 64),Z148⟩,⟨(R Z983 u81 81),(R (R Z5141 u42 42) u106 106),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u93 Z1590 93),Z6076,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2511 113),Z7017,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3876,Z293,Z293⟩,⟨Z1164,Z5342,Z1164,Z1164⟩,⟨Z1847,Z6366,Z1847,Z1847⟩,⟨Z2743,Z7314,Z2743,Z2743⟩⟩,⟨⟨Z486,(R (R Z4842 u42 42) u106 106),Z486,Z486⟩,⟨Z1356,(R (R Z5492 u42 42) u106 106),Z1356,Z1356⟩,⟨Z2069,Z6680,Z2069,Z2069⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7468 u16 16) u80 80),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z594,Z4989,Z594,Z594⟩,⟨Z1447,(R (R Z5688 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u45 Z2303 45),Z6837,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3339,Z7689,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3434,Z7721,(R u1 Z37 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z5030 u39 39) u103 103),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1488 93),(R (R Z5772 u42 42) u106 106),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2337 45),Z6861,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z182,Z3675,Z182,Z182⟩,⟨Z1017,(R (R Z5201 u42 42) u106 106),Z1017,Z1017⟩,⟨Z1750,Z6200,Z1750,Z1750⟩,⟨(R u113 Z2554 113),Z7089,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z340,Z4749,Z340,Z340⟩,⟨(R u120 (R u88 Z1240 88) 120),Z5377,(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,⟨Z1870,Z6508,Z1870,Z1870⟩,⟨Z2785,(R (R Z7403 u16 16) u80 80),Z2785,Z2785⟩⟩,⟨⟨Z525,(R (R Z4913 u39 39) u103 103),Z525,Z525⟩,⟨Z1391,(R (R Z5570 u42 42) u106 106),Z1391,Z1391⟩,⟨Z2199,Z6753,Z2199,Z2199⟩,⟨(R u60 Z3056 60),Z7492,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3491,Z7748,(R u65 Z69 65)⟩,⟨(R Z771 u80 80),(R (R Z5080 u39 39) u103 103),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1505 29),Z5960,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R (R Z6932 u16 16) u80 80),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3764,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1033 88),Z5247,(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R (R Z1812 u97 97) u103 103),Z6280,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u113 Z2603 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4787,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1299 93),Z5432,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z1956,Z6572,Z1956,Z1956⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (R Z7435 u16 16) u80 80),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z551,Z4939,Z551,Z551⟩,⟨Z1412,(R (R Z5617 u39 39) u103 103),Z1412,Z1412⟩,⟨Z2235,(R (R Z6785 u16 16) u80 80),Z2235,Z2235⟩,⟨(R (R Z3182 u61 61) u64 64),Z7522,(R (R Z3182 u61 61) u64 64),(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,Z7779,(R u65 Z116 65)⟩,⟨(R Z934 u81 81),Z5115,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u29 Z1554 29),Z6012,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨Z2478,Z6953,Z2478,Z2478⟩⟩,⟨⟨Z277,Z3821,Z277,Z277⟩,⟨(R Z1119 u24 24),(R (R Z5293 u42 42) u106 106),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1829,(R (R Z6330 u16 16) u80 80),Z1829,Z1829⟩,⟨(R u120 Z2666 120),(R (R Z7296 u16 16) u80 80),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4817,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1344,(R (R Z5465 u39 39) u103 103),Z1344,Z1344⟩,⟨Z1976,Z6632,Z1976,Z1976⟩,⟨(R u113 Z2933 113),(R (R Z7453 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z573,Z4967,Z573,Z573⟩,⟨(R u60 Z1428 60),Z5663,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2275,Z6810,Z2275,Z2275⟩,⟨(R (R Z3313 u124 124) u127 127),Z7582,(R (R Z3313 u124 124) u127 127),(R (R Z3313 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨Z160,Z3618,(R Z7822 u64 64),Z160⟩,⟨(R Z988 u81 81),(R (R Z5157 u39 39) u103 103),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1606,Z6096,Z1606,Z1606⟩,⟨Z2522,Z7054,Z2522,Z2522⟩⟩,⟨⟨Z297,Z3880,Z297,Z297⟩,⟨(R u88 Z1175 88),Z5347,(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1851,Z6392,Z1851,Z1851⟩,⟨(R Z2755 u56 56),Z7346,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z497,Z4857,Z497,Z497⟩,⟨Z1360,Z5521,Z1360,Z1360⟩,⟨(R u120 Z2073 120),Z6704,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u63 (R u60 Z3005 60) 63),(R (R Z7472 u16 16) u80 80),(R u63 (R u60 Z3005 60) 63),(R u63 (R u60 Z3005 60) 63)⟩⟩,⟨⟨Z601,(R (R Z4995 u42 42) u106 106),Z601,Z601⟩,⟨(R Z1461 u124 124),(R (R Z5710 u42 42) u106 106),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u109 Z2314 109),Z6841,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3357,Z7695,Z3357,Z3357⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32558 ok32558)
